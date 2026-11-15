#include "2b-lexer.cpp"
#include <stdint.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unordered_map>
#include <functional>

// 2BC -- BYTEIX-BASIC compiler (Linux x86-64)
// Usage: ./2BC program.2b '>>' program

static const uint64_t BASE = 0x400000;
static const size_t HDR = 64 + 56;
typedef std::vector<uint8_t> Bytes;
static void put8(Bytes &b, uint8_t v) { b.push_back(v); }
static void put16(Bytes &b, uint16_t v) { for (int i=0;i<2;i++) b.push_back((v>>(8*i))&255); }
static void put32(Bytes &b, uint32_t v) { for (int i=0;i<4;i++) b.push_back((v>>(8*i))&255); }
static void put64(Bytes &b, uint64_t v) { for (int i=0;i<8;i++) b.push_back((v>>(8*i))&255); }

struct Patch { size_t at, data_off; };
struct CallPatch { size_t at; };
struct NamedCallPatch { size_t at; std::string name; };

struct Symbol {
    std::string name;
    int scope;
    bool global;
    bool constant;
    bool caged;
    bool subcaged;
    size_t cell_bytes;
};

struct Scope { int parent; };
enum DeclRole { ROLE_PRIMARY, ROLE_CHILD, ROLE_SUBINT, ROLE_SUBCHILD, ROLE_UNCLASSIFIED };
struct Table { std::string name; int scope; std::vector<std::string> texts; std::vector<long> values; bool numeric; size_t text_off, val_off; };
struct Slot { int table; int var; };

static const size_t INPUT_BUF = (size_t)-1;
static const size_t INPUT_MAX = 256;

static const uint8_t readline_code[]={0x53,0x41,0x54,0x49,0x89,0xFC,0x31,0xDB,0x81,0xFB,0xFF,0x00,0x00,0x00,0x73,0x2F,0x49,0x8D,0x34,0x1C,0x31,0xC0,0x31,0xFF,0xBA,0x01,0x00,0x00,0x00,0x0F,0x05,0x48,0x83,0xF8,0x01,0x75,0x0D,0x41,0x0F,0xB6,0x04,0x1C,0x3C,0x0A,0x74,0x11,0xFF,0xC3,0xEB,0xD6,0x85,0xDB,0x75,0x09,0x41,0xC6,0x04,0x24,0x00,0x41,0x5C,0x5B,0xC3,0x85,0xDB,0x74,0x0A,0x41,0x80,0x7C,0x1C,0xFF,0x0D,0x75,0x02,0xFF,0xCB,0x41,0xC6,0x04,0x1C,0x00,0x41,0x5C,0x5B,0xC3};
static const uint8_t match_lit_code[]={0x4C,0x89,0xF7,0x8A,0x06,0x84,0xC0,0x74,0x0C,0x3A,0x07,0x75,0x11,0x48,0xFF,0xC6,0x48,0xFF,0xC7,0xEB,0xEE,0x49,0x89,0xFE,0xB8,0x01,0x00,0x00,0x00,0xC3,0x31,0xC0,0xC3};
static const uint8_t match_set_code[]={0x31,0xC9,0x80,0x3E,0x00,0x74,0x30,0xFF,0xC1,0x4C,0x89,0xF7,0x49,0x89,0xF0,0x41,0x8A,0x00,0x84,0xC0,0x74,0x1B,0x3A,0x07,0x75,0x08,0x49,0xFF,0xC0,0x48,0xFF,0xC7,0xEB,0xED,0x80,0x3E,0x00,0x74,0x05,0x48,0xFF,0xC6,0xEB,0xF6,0x48,0xFF,0xC6,0xEB,0xD1,0x49,0x89,0xFE,0x89,0xC8,0xC3,0x31,0xC0,0xC3};

struct Declaration { std::string name; DeclRole role; std::vector<Token> body; int scope; int line; };

struct Compiler {
    std::vector<Token> t; const char *file; size_t p=0;
    Bytes code, data; std::vector<Patch> patches; std::vector<CallPatch> int_calls; std::vector<NamedCallPatch> named_calls; std::unordered_map<std::string,size_t> named_functions;
    std::vector<Symbol> symbols; std::vector<Scope> scopes; int active_scope=0;
    size_t frame_patch=0;
    int last_manifested_var=-1;
    int pending_subcage_var=-1;
    bool in_named_function=false;
    bool is_final_decl=false;
    std::vector<size_t> decl_exit_jumps;
    bool sequence_mode=false;
    std::vector<Table> tables; std::vector<Slot> last_slots; int cap_counter=0;
    std::vector<CallPatch> rl_calls, ml_calls, ms_calls; bool uses_input=false;

    Compiler(const std::vector<Token>& toks,const char*f):t(toks),file(f){}
    const Token &cur() const { return t[p < t.size() ? p : t.size()-1]; }
    bool fail(const char *msg) { fprintf(stderr,"%s:%d: error: %s\n",file,cur().line,msg); return false; }
    bool expect(TokType ty,const char *what) { if(cur().type!=ty){std::string m=std::string("expected ")+what;return fail(m.c_str());} p++;return true; }
    void syscall(){put8(code,0x0F);put8(code,0x05);}
    void exit_code(uint32_t s){put8(code,0xBF);put32(code,s);put8(code,0xB8);put32(code,60);syscall();}

    void write_string(const std::string&s,uint32_t fd=1){
        if(s.empty())return;
        size_t off=data.size();data.insert(data.end(),s.begin(),s.end());
        put8(code,0xB8);put32(code,1); put8(code,0xBF);put32(code,fd);
        put8(code,0x48);put8(code,0x8D);put8(code,0x35);patches.push_back({code.size(),off});put32(code,0);
        put8(code,0xBA);put32(code,(uint32_t)s.size());syscall();
    }

    int find_var(const std::string&n) const {
        int scope=active_scope;
        while(scope>=0){
            for(int i=(int)symbols.size()-1;i>=0;i--) if(symbols[i].scope==scope&&symbols[i].name==n)return i;
            scope=scopes[scope].parent;
        }
        for(int i=(int)symbols.size()-1;i>=0;i--)if(symbols[i].global&&symbols[i].name==n)return i;
        return -1;
    }
    int find_current_var(const std::string&n) const {
        for(int i=(int)symbols.size()-1;i>=0;i--)if(symbols[i].scope==active_scope&&symbols[i].name==n)return i;
        return -1;
    }
    int declare_var(const std::string&n,bool constant,bool global=false){
        int target_scope=global?0:active_scope;
        for(int i=(int)symbols.size()-1;i>=0;i--)if(symbols[i].scope==target_scope&&symbols[i].name==n){std::string m="variable '"+n+"' is already declared in this scope";fail(m.c_str());return -1;}
        symbols.push_back({n,target_scope,global,constant,false,false,8});return (int)symbols.size()-1;
    }

    static int32_t disp(int i){return -8*(i+1);}
    void load(int i){put8(code,0x48);put8(code,0x8B);put8(code,0x85);put32(code,(uint32_t)disp(i));}
    void store(int i){put8(code,0x48);put8(code,0x89);put8(code,0x85);put32(code,(uint32_t)disp(i));}
    void push(){put8(code,0x50);} void pop(){put8(code,0x58);} void mov_rcx_rax(){put8(code,0x48);put8(code,0x89);put8(code,0xC1);}
    size_t jmp(uint8_t op1,uint8_t op2=0){if(op2){put8(code,op1);put8(code,op2);}else put8(code,op1);size_t at=code.size();put32(code,0);return at;}
    void patch_to(size_t at,size_t target){int32_t rel=(int32_t)(target-(at+4));for(int i=0;i<4;i++)code[at+i]=(uint8_t)((uint32_t)rel>>(8*i));}
    void patch_here(size_t at){patch_to(at,code.size());}
    void call_print_int(){put8(code,0xE8);int_calls.push_back({code.size()});put32(code,0);}

    // Emit Linux x86-64 mmap(NULL, bytes, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
    void emit_cage_alloc(int idx, size_t bytes) {
        if (bytes == 0) bytes = 8;
        put8(code,0xB8);put32(code,9);                         // sys_mmap
        put8(code,0x31);put8(code,0xFF);                       // addr = NULL
        put8(code,0xBE);put32(code,(uint32_t)bytes);           // length = bytes
        put8(code,0xBA);put32(code,3);                         // PROT_READ | PROT_WRITE
        put8(code,0x41);put8(code,0xBA);put32(code,0x22);      // MAP_PRIVATE | MAP_ANONYMOUS
        put8(code,0x49);put8(code,0xC7);put8(code,0xC0);put32(code,0xFFFFFFFF); // fd = -1
        put8(code,0x45);put8(code,0x31);put8(code,0xC9);      // offset = 0
        syscall();
        put8(code,0x48);put8(code,0x3D);put32(code,0xFFFFF001);
        size_t ok=jmp(0x0F,0x82);
        put8(code,0x31);put8(code,0xC0);
        patch_here(ok);
        store(idx);
    }

    // Emit Linux x86-64 munmap(ptr, bytes)
    void emit_cage_release(int idx) {
        load(idx);
        put8(code,0x48);put8(code,0x85);put8(code,0xC0);
        size_t skip=jmp(0x0F,0x84);
        put8(code,0x48);put8(code,0x89);put8(code,0xC7);      // rdi = ptr
        put8(code,0xBE);put32(code,(uint32_t)symbols[idx].cell_bytes); // rsi = length
        put8(code,0xB8);put32(code,11);                        // sys_munmap
        syscall();
        put8(code,0x31);put8(code,0xC0);
        store(idx);
        patch_here(skip);
    }

    // Automatic end-of-lifecycle cleanup for caged symbols that were NOT moved into a manual subcage
    void emit_auto_cage_cleanup() {
        for (int i = (int)symbols.size() - 1; i >= 0; i--) {
            if (symbols[i].caged && !symbols[i].subcaged) {
                emit_cage_release(i);
            }
        }
    }

    static size_t parse_cell_bytes(const Token &tok) {
        unsigned long bits = strtoul(tok.text.c_str(), NULL, 10);
        if (tok.type == T_CELL_SIZE) {
            return (size_t)((bits + 7) / 8); // e.g. 16bc -> 2 bytes, 32bc -> 4 bytes, 64bc -> 8 bytes
        }
        return (size_t)bits;
    }

    size_t add_cstr(const std::string&x){size_t off=data.size();data.insert(data.end(),x.begin(),x.end());data.push_back(0);return off;}
    void lea_data(uint8_t rex,uint8_t modrm,size_t off){put8(code,rex);put8(code,0x8D);put8(code,modrm);patches.push_back({code.size(),off});put32(code,0);}
    void call_to(std::vector<CallPatch>&v){put8(code,0xE8);v.push_back({code.size()});put32(code,0);}

    int find_table(const std::string&n) const {
        int scope=active_scope;
        while(scope>=0){
            for(int i=(int)tables.size()-1;i>=0;i--) if(tables[i].scope==scope&&tables[i].name==n)return i;
            scope=scopes[scope].parent;
        }
        return -1;
    }
    bool parse_project_property(std::string&name) {
        if(cur().type!=T_IDENT)return fail("expected a data table name");
        name=cur().text;p++;
        if(!expect(T_LPAREN,"'(' after data table name")||
           cur().type!=T_IDENT||cur().text!="project")
            return fail("expected a project number in data table reference");
        p++;
        if(cur().type!=T_NUMBER)return fail("expected a project number in data table reference");
        name+=".project"+cur().text;p++;
        if(!expect(T_LPAREN,"'(' before project property")||cur().type!=T_IDENT)
            return fail("expected a project property name");
        name+="."+cur().text;p++;
        if(!expect(T_RPAREN,"')' after project property")||
           !expect(T_RPAREN,"')' after data table reference"))return false;
        return true;
    }
    bool parse_table_decl(){
        Table tb;tb.name=cur().text;tb.scope=active_scope;tb.numeric=true;p+=3;
        for(const Table&o:tables)if(o.scope==active_scope&&o.name==tb.name)return fail("data table is already declared in this int");
        while(cur().type!=T_RBRACE){
            if(cur().type==T_EOF)return fail("missing '}' in data table");
            if(cur().type==T_COMMA){p++;continue;}
            std::string txt;long val=0;
            switch(cur().type){
                case T_NUMBER:{bool hex=cur().text.size()>2&&cur().text[0]=='0'&&(cur().text[1]=='x'||cur().text[1]=='X');val=strtol(cur().text.c_str(),NULL,hex?16:10);txt=std::to_string(val);break;}
                case T_CHARLIT:val=strtol(cur().text.c_str(),NULL,10);txt=std::string(1,(char)val);tb.numeric=false;break;
                case T_STRING:txt=cur().text;tb.numeric=false;break;
                case T_PLUS:txt="+";val='+';tb.numeric=false;break;
                case T_MINUS:txt="-";val='-';tb.numeric=false;break;
                case T_STAR:txt="*";val='*';tb.numeric=false;break;
                case T_SLASH:txt="/";val='/';tb.numeric=false;break;
                default:return fail("data table items must be numbers, characters, strings, or + - * /");
            }
            if(txt.empty())return fail("data table items cannot be empty");
            tb.texts.push_back(txt);tb.values.push_back(val);p++;
        }
        p++;
        if(tb.texts.empty())return fail("data table must have at least one item");
        if(cur().type==T_SEMI)p++;
        tb.text_off=data.size();
        for(const std::string&x:tb.texts){data.insert(data.end(),x.begin(),x.end());data.push_back(0);}
        data.push_back(0);
        tb.val_off=data.size();
        for(long v:tb.values)for(int k=0;k<8;k++)data.push_back((uint8_t)(((uint64_t)(int64_t)v)>>(8*k)));
        tables.push_back(tb);
        return true;
    }

    bool skim_statement() {
        p++;
        if(cur().type!=T_IDENT||cur().text!="for")return fail("expected 'for' after 'skim'");
        p++;
        if(cur().type==T_STRING){
            p++;
            if(cur().type!=T_IDENT||cur().text!="in")return fail("expected 'in' after skim search value");
            p++;
            std::string name;
            if(!parse_project_property(name))return false;
            int index=find_table(name);
            if(index<0){std::string message="unknown data table property '"+name+"'";return fail(message.c_str());}
            if(tables[index].numeric||tables[index].texts.size()!=1)
                return fail("skim search requires a single string property");
        } else {
            std::string name;
            if(!parse_project_property(name))return false;
            int index=find_table(name);
            if(index<0){std::string message="unknown data table property '"+name+"'";return fail(message.c_str());}
            std::string alias=name.substr(name.rfind('.')+1);
            if(find_table(alias)>=0)return fail("skim result name is already declared");
            Table result=tables[index];
            result.name=alias;
            result.scope=active_scope;
            tables.push_back(result);
        }
        if(cur().type==T_SEMI)p++;
        return true;
    }

    bool parse_global_table_level(const std::string&prefix) {
        if(!expect(T_LBRACE,"'{' after global data table"))return false;
        while(cur().type!=T_RBRACE && cur().type!=T_EOF){
            if(cur().type==T_COMMA || cur().type==T_SEMI){p++;continue;}
            if(cur().type!=T_IDENT)return fail("expected a property name in global data table");
            std::string key=cur().text;p++;
            std::string full=prefix.empty()?key:prefix+"."+key;
            if(cur().type==T_EQUALS && p+1<t.size() && t[p+1].type==T_LBRACE){
                p++;
                if(!parse_global_table_level(full))return false;
            } else if(cur().type==T_COLON || cur().type==T_EQUALS){
                p++;
                if(cur().type!=T_STRING && cur().type!=T_NUMBER && cur().type!=T_CHARLIT)
                    return fail("global data table properties must be strings, numbers, or characters");
                Table item;item.name=full;item.scope=0;item.numeric=(cur().type==T_NUMBER || cur().type==T_CHARLIT);
                item.texts.push_back(cur().text);
                long value=0;
                if(cur().type==T_NUMBER)value=strtol(cur().text.c_str(),NULL,0);
                else if(cur().type==T_CHARLIT)value=strtol(cur().text.c_str(),NULL,10);
                item.values.push_back(value);p++;
                item.text_off=data.size();data.insert(data.end(),item.texts[0].begin(),item.texts[0].end());data.push_back(0);
                item.val_off=data.size();for(int k=0;k<8;k++)data.push_back((uint8_t)(((uint64_t)(int64_t)value)>>(8*k)));
                tables.push_back(item);
            } else return fail("expected ':' or '= {' after global data table property");
        }
        if(!expect(T_RBRACE,"'}' to close global data table"))return false;
        if(cur().type==T_SEMI)p++;
        return true;
    }

    bool parse_global_decl(){
        p++; // global
        if(cur().type==T_MANIFEST){
            p++;
            if(!expect(T_LPAREN,"'(' after global manifest") || cur().type!=T_IDENT)return fail("expected listener name inside global manifest(...)");
            std::string listener=cur().text;p++;
            if(!expect(T_RPAREN,"')' after global manifest"))return false;
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(listener,false,true);if(idx<0)return false;
            put8(code,0x31);put8(code,0xC0);store(idx);
            return true;
        }
        if(cur().type!=T_IDENT)return fail("expected a name after 'global'");
        std::string name=cur().text;p++;
        if(cur().type!=T_EQUALS)return fail("expected '=' after global name");
        if(p+1<t.size() && t[p+1].type==T_LBRACE){
            if(find_table(name)>=0)return fail("global data table is already declared");
            bool structured=(p+3<t.size() && t[p+2].type==T_IDENT &&
                (t[p+3].type==T_COLON || t[p+3].type==T_EQUALS));
            if(structured){p++;return parse_global_table_level(name);}
            // Existing BYTEIX-BASIC list-style data table: global numbers = { 1, 2, 3 }
            p--; // rewind from '=' to the table identifier for parse_table_decl()
            int saved_scope=active_scope;active_scope=0;
            bool ok=parse_table_decl();active_scope=saved_scope;
            return ok;
        }
        p++;
        if(cur().type==T_STRING){
            std::string value=cur().text;p++;if(cur().type==T_SEMI)p++;
            Table item;item.name=name;item.scope=0;item.numeric=false;item.texts.push_back(value);item.values.push_back(0);
            item.text_off=data.size();data.insert(data.end(),value.begin(),value.end());data.push_back(0);
            item.val_off=data.size();for(int k=0;k<8;k++)data.push_back(0);tables.push_back(item);
            return true;
        }
        if(!expr())return false;
        if(cur().type==T_SEMI)p++;
        int idx=declare_var(name,false,true);if(idx<0)return false;store(idx);return true;
    }

    bool input_compare_ahead() const {
        return cur().type==T_IDENT&&cur().text=="input"&&p+4<t.size()&&(t[p+1].type==T_EQUALS||t[p+1].type==T_EQEQ)&&
               t[p+2].type==T_LPAREN&&t[p+3].type==T_STRING&&t[p+4].type==T_RPAREN;
    }
    void emit_read_input(){uses_input=true;lea_data(0x48,0x3D,INPUT_BUF);call_to(rl_calls);}
    bool compile_input_match(const std::string&pat,std::vector<size_t>&fails){
        struct Part{bool slot;std::string lit;int table;};
        std::vector<Part> parts;std::string lit;
        for(size_t i=0;i<pat.size();i++){
            size_t close;
            if(pat[i]=='{'&&(close=pat.find('}',i+1))!=std::string::npos){
                std::string name=pat.substr(i+1,close-i-1);int ti=find_table(name);
                if(ti<0){std::string m="unknown data table '"+name+"' in input pattern";return fail(m.c_str());}
                if(!lit.empty()){parts.push_back({false,lit,-1});lit.clear();}
                parts.push_back({true,"",ti});i=close;
            } else lit+=pat[i];
        }
        if(!lit.empty())parts.push_back({false,lit,-1});
        last_slots.clear();
        lea_data(0x4C,0x35,INPUT_BUF);
        for(const Part&pt:parts){
            if(!pt.slot){lea_data(0x48,0x35,add_cstr(pt.lit));call_to(ml_calls);}
            else{lea_data(0x48,0x35,tables[pt.table].text_off);call_to(ms_calls);}
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);
            fails.push_back(jmp(0x0F,0x84));
            if(pt.slot){int v=declare_var("$cap"+std::to_string(cap_counter++),false);if(v<0)return false;store(v);last_slots.push_back({pt.table,v});}
        }
        put8(code,0x41);put8(code,0x80);put8(code,0x3E);put8(code,0x00);
        fails.push_back(jmp(0x0F,0x85));
        return true;
    }
    void load_capture_value(const Slot&sl){
        load(sl.var);lea_data(0x48,0x0D,tables[sl.table].val_off);
        put8(code,0x48);put8(code,0x8B);put8(code,0x44);put8(code,0xC1);put8(code,0xF8);
    }
    bool emit_eval(const std::vector<int>&terms){
        if(last_slots.size()!=3||terms.size()!=3)return fail("expression must be: NUMBERTABLE + OPERATORTABLE + NUMBERTABLE, repeating the input pattern");
        for(int i=0;i<3;i++)if(terms[i]!=last_slots[i].table)return fail("expression must name the input pattern's data tables in the same order");
        if(!tables[last_slots[0].table].numeric||!tables[last_slots[2].table].numeric)return fail("operands of an expression must come from number-only data tables");
        for(const std::string&x:tables[last_slots[1].table].texts)if(x!="+"&&x!="-"&&x!="*"&&x!="/")return fail("the operator data table may only contain + - * /");
        load_capture_value(last_slots[0]);push();
        load_capture_value(last_slots[2]);mov_rcx_rax();pop();
        put8(code,0x48);put8(code,0x8B);put8(code,0x95);put32(code,(uint32_t)disp(last_slots[1].var));
        lea_data(0x4C,0x05,tables[last_slots[1].table].val_off);
        put8(code,0x49);put8(code,0x8B);put8(code,0x54);put8(code,0xD0);put8(code,0xF8);
        std::vector<size_t> to_print,to_end;
        auto arm=[&](uint8_t ch,std::function<void()> body){
            put8(code,0x48);put8(code,0x83);put8(code,0xFA);put8(code,ch);
            size_t nx=jmp(0x0F,0x85);body();to_print.push_back(jmp(0xE9));patch_here(nx);
        };
        arm('+',[&]{put8(code,0x48);put8(code,0x01);put8(code,0xC8);});
        arm('-',[&]{put8(code,0x48);put8(code,0x29);put8(code,0xC8);});
        arm('*',[&]{put8(code,0x48);put8(code,0x0F);put8(code,0xAF);put8(code,0xC1);});
        arm('/',[&]{
            put8(code,0x48);put8(code,0x85);put8(code,0xC9);
            size_t ok=jmp(0x0F,0x85);
            write_string("error: division by zero\n",2);
            to_end.push_back(jmp(0xE9));patch_here(ok);
            put8(code,0x48);put8(code,0x99);put8(code,0x48);put8(code,0xF7);put8(code,0xF9);
        });
        for(size_t j:to_print)patch_here(j);
        call_print_int();write_string("\n");
        for(size_t j:to_end)patch_here(j);
        return true;
    }

    bool skip_example(){
        if(!(cur().type==T_IDENT&&cur().text=="example"&&p+1<t.size()&&t[p+1].type==T_COLON))return false;
        int base=cur().indent,line=cur().line;p+=2;
        while(cur().type!=T_EOF&&(cur().line==line||cur().indent>base))p++;
        return true;
    }
    void skip_then(){if(cur().type==T_IDENT&&cur().text=="then"&&p+1<t.size()&&t[p+1].type==T_COLON)p+=2;}

    void load_cell_deref(int idx) {
        load(idx);
        size_t bytes = symbols[idx].cell_bytes;
        if (bytes == 1) { put8(code,0x0F);put8(code,0xB6);put8(code,0x00); }        // movzx eax, byte [rax]
        else if (bytes == 2) { put8(code,0x0F);put8(code,0xB7);put8(code,0x00); }   // movzx eax, word [rax]
        else if (bytes == 4) { put8(code,0x8B);put8(code,0x00); }                    // mov eax, dword [rax]
        else { put8(code,0x48);put8(code,0x8B);put8(code,0x00); }                    // mov rax, qword [rax]
    }

    void store_cell_deref(int idx) {
        // Assumes value is on stack (pushed) and rax holds target address
        mov_rcx_rax();
        pop();
        size_t bytes = symbols[idx].cell_bytes;
        if (bytes == 1) { put8(code,0x88);put8(code,0x01); }                         // mov byte [rcx], al
        else if (bytes == 2) { put8(code,0x66);put8(code,0x89);put8(code,0x01); }    // mov word [rcx], ax
        else if (bytes == 4) { put8(code,0x89);put8(code,0x01); }                    // mov dword [rcx], eax
        else { put8(code,0x48);put8(code,0x89);put8(code,0x01); }                    // mov qword [rcx], rax
    }

    bool factor(){
        if(cur().type==T_NUMBER || cur().type==T_CHARLIT){unsigned long v=strtoul(cur().text.c_str(),NULL,(cur().type==T_NUMBER&&cur().text.size()>2&&cur().text[0]=='0'&&(cur().text[1]=='x'||cur().text[1]=='X'))?16:10);if(v>0xffffffffUL)return fail("integer literal too large (maximum 0xFFFFFFFF)");put8(code,0xB8);put32(code,(uint32_t)v);p++;return true;}
        if(cur().type==T_IDENT && cur().text=="char" && find_var("char")<0){
            int idx=declare_var("char",false);if(idx<0)return false;
            if(!sequence_mode){
                const uint8_t read_char[]={0x48,0x83,0xEC,0x08,0x48,0x89,0xE6,0x31,0xC0,0x31,0xFF,0xBA,0x01,0x00,0x00,0x00,0x0F,0x05,0x0F,0xB6,0x04,0x24,0x48,0x83,0xC4,0x08};
                code.insert(code.end(),read_char,read_char+sizeof(read_char));store(idx);
            }
            load(idx);p++;return true;
        }
        if(cur().type==T_RAW_ADDR){
            p++;if(!expect(T_LPAREN,"'(' after raw_addr")||cur().type!=T_IDENT)return fail("expected caged variable inside raw_addr(...)");
            std::string n=cur().text;int i=find_var(n);
            if(i<0)return fail("undefined variable in raw_addr");
            if(!symbols[i].subcaged)return fail("raw_addr(...) requires the memory to be moved into a subcage first");
            p++;if(!expect(T_RPAREN,"')' after raw_addr variable"))return false;
            load(i); // returns raw virtual address in rax
            return true;
        }
        if(cur().type==T_LBRACE){
            p++; if(cur().type!=T_IDENT)return fail("expected a variable name inside memory reference braces");
            std::string n=cur().text;int i=find_var(n);if(i<0){std::string m="undefined variable '"+n+"' in memory reference";return fail(m.c_str());}p++;
            if(!expect(T_RBRACE,"'}' after memory reference"))return false;
            if(symbols[i].caged) load_cell_deref(i);
            else { load(i); put8(code,0x48);put8(code,0x8B);put8(code,0x00); }
            return true;
        }
        if(cur().type==T_IDENT){
            std::string n=cur().text;int i=find_var(n);
            if(i<0){std::string m="undefined variable '"+n+"'";return fail(m.c_str());}
            p++;if(cur().type==T_LPAREN&&p+1<t.size()&&t[p+1].type==T_RPAREN){p+=2;}
            if(symbols[i].caged) load_cell_deref(i);
            else load(i);
            return true;
        }
        if(cur().type==T_LPAREN){p++;if(!expr())return false;return expect(T_RPAREN,"')'");}
        if(cur().type==T_NOT){
            p++;if(!factor())return false;
            put8(code, 0x48);put8(code, 0x85);put8(code, 0xC0);
            put8(code, 0x0F);put8(code, 0x94);put8(code, 0xC0);
            put8(code, 0x48);put8(code, 0x0F);put8(code, 0xB6);put8(code, 0xC0);
            return true;
        }
        return fail("expected a number, variable, or parenthesized expression");
    }

    bool term(){
        if(!factor())return false;
        while(cur().type==T_STAR||cur().type==T_SLASH||cur().type==T_AMPERSAND||cur().type==T_PIPE||cur().type==T_CARET||cur().type==T_SHL||cur().type==T_SHR){
            TokType op=cur().type;p++;push();if(!factor())return false;mov_rcx_rax();pop();
            if(op==T_STAR){put8(code,0x48);put8(code,0x0F);put8(code,0xAF);put8(code,0xC1);}
            else if(op==T_SLASH){put8(code,0x48);put8(code,0x99);put8(code,0x48);put8(code,0xF7);put8(code,0xF9);}
            else if(op==T_AMPERSAND){put8(code,0x48);put8(code,0x23);put8(code,0xC1);}
            else if(op==T_PIPE){put8(code,0x48);put8(code,0x0B);put8(code,0xC1);}
            else if(op==T_CARET){put8(code,0x48);put8(code,0x31);put8(code,0xC1);}
            else if(op==T_SHL){put8(code,0x48);put8(code,0xD3);put8(code,0xE0);}
            else if(op==T_SHR){put8(code,0x48);put8(code,0xD3);put8(code,0xE8);}
        }
        return true;
    }
    bool expr(){
        if(!term())return false;
        while(cur().type==T_PLUS||cur().type==T_MINUS){
            TokType op=cur().type;p++;push();if(!term())return false;mov_rcx_rax();pop();put8(code,0x48);
            if(op==T_PLUS){put8(code,0x01);put8(code,0xC8);}else{put8(code,0x29);put8(code,0xC8);}
        }
        return true;
    }

    size_t emit_false_jump(TokType op){switch(op){case T_EQUALS:case T_EQEQ:return jmp(0x0F,0x85);case T_NE:case T_NOT:return jmp(0x0F,0x84);case T_GREATER:return jmp(0x0F,0x8E);case T_LESS:return jmp(0x0F,0x8D);case T_GE:return jmp(0x0F,0x8C);case T_LE:return jmp(0x0F,0x8F);default:return jmp(0x0F,0x85);}}

    bool print_interpolated(const std::string&s){
        std::string printable = s;
        if (sequence_mode && in_named_function && !printable.empty() && printable.back() == '\n')
            printable.pop_back();
        const std::string &output = printable;
        size_t pos=0;
        while(pos<output.size()){
            size_t open=output.find('{',pos);
            if(open==std::string::npos){write_string(output.substr(pos));break;}
            size_t close=output.find('}',open+1);
            if(close==std::string::npos){write_string(output.substr(pos));break;}
            write_string(output.substr(pos,open-pos));
            std::string name=output.substr(open+1,close-open-1);
            int idx=find_var(name);
            if(idx>=0){
                if(symbols[idx].caged) load_cell_deref(idx);
                else load(idx);
                call_print_int();
            } else {
                std::string marker="."+name+".";
                std::vector<int> properties;
                for(int i=0;i<(int)tables.size();i++)
                    if(tables[i].scope==0&&tables[i].name.find(marker)!=std::string::npos)
                        properties.push_back(i);
                if(properties.empty()){
                    std::string m="unknown variable or data table '"+name+"' in string interpolation";
                    return fail(m.c_str());
                }
                for(size_t i=0;i<properties.size();i++){
                    if(i)write_string(", ");
                    const Table&property=tables[properties[i]];
                    if(property.numeric){
                        put8(code,0xB8);put32(code,(uint32_t)property.values[0]);
                        call_print_int();
                    } else {
                        write_string(property.texts[0]);
                    }
                }
            }
            pos=close+1;
        }
        return true;
    }

    bool statement_block(int base_indent) {
        if(cur().type==T_EOF||cur().indent<base_indent)
            return fail("conditional branch requires a body");
        const int body_indent=cur().indent;
        bool found=false;
        while(cur().type!=T_EOF){
            if((cur().type==T_ELSE||cur().type==T_ELIF)&&cur().indent>=base_indent)break;
            if(found&&cur().indent<body_indent)break;
            size_t old=p;
            if(!statement())return false;
            if(p==old)return fail("compiler made no progress in statement block");
            found=true;
            while(skip_example()) {}
        }
        return found?true:fail("conditional branch requires a body");
    }

    bool os_changedir_statement() {
        p += 3;
        if (!expect(T_LPAREN, "'(' after os.changedir")) return false;

        size_t path_off;
        if (cur().type == T_STRING) {
            path_off = add_cstr(cur().text);
            p++;
        } else if (cur().type == T_IDENT) {
            std::string name = cur().text;
            p++;
            while (cur().type == T_DOT) {
                p++;
                if (cur().type != T_IDENT) return fail("expected a property name after '.' in os.changedir");
                name += "." + cur().text;
                p++;
            }
            int index = find_table(name);
            if (index < 0) {
                std::string message = "unknown string property '" + name + "' in os.changedir";
                return fail(message.c_str());
            }
            if (tables[index].numeric || tables[index].texts.size() != 1)
                return fail("os.changedir expects a single string path");
            path_off = tables[index].text_off;
        } else {
            return fail("os.changedir expects a string literal or global string property");
        }

        if (!expect(T_RPAREN, "')' after os.changedir path")) return false;
        if (cur().type == T_SEMI) p++;

        lea_data(0x48, 0x3D, path_off);
        put8(code, 0xB8); put32(code, 80);
        syscall();
        put8(code, 0x48); put8(code, 0x85); put8(code, 0xC0);
        size_t succeeded = jmp(0x0F, 0x89);
        write_string("error: os.changedir failed\n", 2);
        exit_code(1);
        patch_here(succeeded);
        return true;
    }

    bool parse_conditional_test(std::vector<size_t>& false_jumps) {
        if (input_compare_ahead()) {
            std::string pat = t[p + 3].text;
            p += 5;
            emit_read_input();
            if (!compile_input_match(pat, false_jumps)) return false;
            if (cur().type == T_SEMI) p++;
            return true;
        }

        if(cur().type==T_STRING&&p+1<t.size()&&t[p+1].type==T_IDENT&&t[p+1].text=="in"){
            std::string needle=cur().text;p+=2;
            std::string name;
            if(!parse_project_property(name))return false;
            int index=find_table(name);
            if(index<0){std::string message="unknown data table property '"+name+"'";return fail(message.c_str());}
            if(tables[index].numeric||tables[index].texts.size()!=1)
                return fail("the right side of 'in' must be a single string property");
            if(tables[index].texts[0].find(needle)==std::string::npos)
                false_jumps.push_back(jmp(0xE9));
            if(cur().type==T_SEMI)p++;
            return true;
        }

        if (!expr()) return false;
        TokType op = cur().type;
        if (op != T_EQUALS && op != T_EQEQ && op != T_NE &&
            op != T_GREATER && op != T_LESS && op != T_GE &&
            op != T_LE && op != T_NOT)
            return fail("expected comparison operator in conditional statement");

        p++;
        push();
        if (!expr()) return false;
        mov_rcx_rax();
        pop();
        put8(code, 0x48); put8(code, 0x39); put8(code, 0xC8);
        if (cur().type == T_SEMI) p++;
        false_jumps.push_back(emit_false_jump(op));
        return true;
    }

    bool if_statement() {
        const int base_indent=cur().indent;
        p++; // consume if
        std::vector<size_t> false_jumps;
        if (!parse_conditional_test(false_jumps)) return false;
        skip_then();
        std::vector<size_t> end_jumps;
        while (true) {
            if (!statement_block(base_indent)) return false;

            if (cur().type == T_ELIF && cur().indent >= base_indent) {
                end_jumps.push_back(jmp(0xE9));
                for (size_t j : false_jumps) patch_here(j);
                false_jumps.clear();
                p++;
                if (!parse_conditional_test(false_jumps)) return false;
                skip_then();
                continue;
            }

            if (cur().type == T_ELSE && cur().indent >= base_indent) {
                end_jumps.push_back(jmp(0xE9));
                for (size_t j : false_jumps) patch_here(j);
                p++;
                if (!expect(T_COLON, "':' after else") || !statement_block(base_indent)) return false;
            } else {
                for (size_t j : false_jumps) patch_here(j);
            }

            for (size_t j : end_jumps) patch_here(j);
            return true;
        }
    }

    // `elif` starts a fresh conditional. It does not attach to, or continue,
    // the preceding `if`; its condition is evaluated independently.
    bool elif_statement() {
        const int base_indent=cur().indent;
        p++; // consume elif
        std::vector<size_t> false_jumps;
        if (!parse_conditional_test(false_jumps)) return false;
        skip_then();
        if (!statement_block(base_indent)) return false;
        if (cur().type == T_ELSE && cur().indent >= base_indent) {
            size_t skip_else = jmp(0xE9);
            for (size_t j : false_jumps) patch_here(j);
            p++;
            if (!expect(T_COLON, "':' after else") || !statement_block(base_indent)) return false;
            patch_here(skip_else);
        } else {
            for (size_t j : false_jumps) patch_here(j);
        }
        return true;
    }

    bool comparison_operator(TokType op) const { return op==T_EQUALS||op==T_EQEQ||op==T_NE||op==T_GREATER||op==T_LESS||op==T_GE||op==T_LE||op==T_NOT; }
    bool during_statement(){
        const int base_indent=cur().indent;
        p++;
        const bool parenthesized = cur().type == T_LPAREN;
        if (parenthesized) p++;
        size_t loop_head=code.size();
        if(!expr())return false;
        TokType op=cur().type;
        size_t exit_jump;
        if(comparison_operator(op)){
            p++;
            push();
            if(!expr())return false;
            mov_rcx_rax();pop();
            put8(code,0x48);put8(code,0x39);put8(code,0xC8);
            exit_jump=emit_false_jump(op);
        } else {
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);
            exit_jump=jmp(0x0F,0x84);
        }
        if(parenthesized&&!expect(T_RPAREN,"')' after during condition"))return false;
        if(cur().type==T_SEMI)p++;

        size_t body_start=p;
        while(cur().type!=T_EOF && cur().indent>base_indent){
            size_t old=p;
            if(!statement())return false;
            if(p==old)return fail("compiler made no progress in during body");
        }
        if(p==body_start)return fail("during requires an indented body");
        size_t back=jmp(0xE9);patch_to(back,loop_head);
        patch_here(exit_jump);
        return true;
    }

    bool parse_constant_decl(){
        p++; if(cur().type!=T_IDENT||cur().text!="var")return fail("expected 'var' after 'constant'");p++;
        if(cur().type!=T_STRING)return fail("expected quoted variable name after 'var'");std::string name=cur().text;p++;
        if(!expect(T_LPAREN,"'(' after constant name")||!expect(T_RPAREN,"')' after constant name")||!expect(T_EQUALS,"'=' after constant declaration"))return false;
        if(!expr())return false; if(cur().type==T_SEMI)p++;
        int idx=declare_var(name,true);if(idx<0)return false;store(idx);return true;
    }

    // Parse cell size clause: cage (16bc); or cage; (16bc)
    bool parse_cage_size(size_t &out_bytes) {
        if (cur().type == T_SEMI) p++;
        if (!expect(T_LPAREN, "'(' before cell size")) return false;
        if (cur().type != T_CELL_SIZE && cur().type != T_NUMBER)
            return fail("expected bit-cell size such as '16bc' or '32bc'");
        out_bytes = parse_cell_bytes(cur());
        p++;
        if (!expect(T_RPAREN, "')' after cell size")) return false;
        if (cur().type == T_SEMI) p++;
        return true;
    }

    bool statement(){
        if(cur().type==T_GLOBAL)return parse_global_decl();
        if(cur().type==T_IDENT&&p+2<t.size()&&t[p+1].type==T_EQUALS&&t[p+2].type==T_LBRACE)return parse_table_decl();
        if(skip_example())return true;

        // 1. manifest(name)
        if(cur().type==T_MANIFEST){
            p++;
            if(!expect(T_LPAREN,"'(' after manifest")||cur().type!=T_IDENT)return fail("expected memory identifier inside manifest(...)");
            std::string name=cur().text;p++;
            if(!expect(T_RPAREN,"')' after manifest identifier"))return false;
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(name,false);
            if(idx<0)return false;
            symbols[idx].caged=true;
            symbols[idx].subcaged=false;
            last_manifested_var=idx;
            put8(code,0x31);put8(code,0xC0);store(idx);
            return true;
        }

        // 2. assign(name); cage (16bc);  OR  assign(name); cage; (16bc)
        if(cur().type==T_ASSIGN){
            p++;
            if(!expect(T_LPAREN,"'(' after assign")||cur().type!=T_IDENT)return fail("expected memory identifier inside assign(...)");
            std::string name=cur().text;int idx=find_var(name);
            if(idx<0)return fail("cannot assign unmanifested memory identifier");
            p++;
            if(!expect(T_RPAREN,"')' after assign identifier"))return false;
            if(cur().type==T_SEMI)p++;
            if(!expect(T_CAGE,"'cage' custody directive after assign(...)"))return false;
            size_t cell_bytes=8;
            if(!parse_cage_size(cell_bytes))return false;
            symbols[idx].caged=true;
            symbols[idx].subcaged=false;
            symbols[idx].cell_bytes=cell_bytes;
            emit_cage_alloc(idx, cell_bytes);
            return true;
        }

        // Standalone cage (16bc); binding to the last manifested variable
        if(cur().type==T_CAGE){
            p++;
            if(last_manifested_var<0)return fail("'cage' requires a preceding manifest(...)");
            size_t cell_bytes=8;
            if(!parse_cage_size(cell_bytes))return false;
            symbols[last_manifested_var].caged=true;
            symbols[last_manifested_var].cell_bytes=cell_bytes;
            emit_cage_alloc(last_manifested_var, cell_bytes);
            return true;
        }

        // 3. modify(cage(name)) = { cage (32bc); }
        if(cur().type==T_MODIFY){
            p++;
            if(!expect(T_LPAREN,"'(' after modify")||!expect(T_CAGE,"'cage' inside modify(...)"))return false;
            if(!expect(T_LPAREN,"'(' after cage")||cur().type!=T_IDENT)return fail("expected caged variable name inside modify(cage(...))");
            std::string name=cur().text;int idx=find_var(name);
            if(idx<0)return fail("unknown caged memory variable in modify");
            if(!symbols[idx].caged)return fail("modify(cage(...)) can only target caged memory");
            p++;
            if(!expect(T_RPAREN,"')' after variable")||!expect(T_RPAREN,"')' after cage(...)"))return false;
            if(!expect(T_EQUALS,"'=' after modify(cage(...))")||!expect(T_LBRACE,"'{' to begin modify block"))return false;
            while(cur().type!=T_RBRACE && cur().type!=T_EOF){
                if(cur().type==T_CAGE){
                    p++;
                    size_t new_bytes=8;
                    if(!parse_cage_size(new_bytes))return false;
                    // Re-allocate cell to new bit-cell size
                    emit_cage_release(idx);
                    symbols[idx].cell_bytes=new_bytes;
                    emit_cage_alloc(idx, new_bytes);
                } else {
                    if(!statement())return false;
                }
            }
            if(!expect(T_RBRACE,"'}' to close modify block"))return false;
            if(cur().type==T_SEMI)p++;
            return true;
        }

        // 4. move(cage(name)); subcage;
        if(cur().type==T_MOVE){
            p++;
            if(!expect(T_LPAREN,"'(' after move")||!expect(T_CAGE,"'cage' inside move(...)"))return false;
            if(!expect(T_LPAREN,"'(' after cage")||cur().type!=T_IDENT)return fail("expected caged variable name inside move(cage(...))");
            std::string name=cur().text;int idx=find_var(name);
            if(idx<0)return fail("unknown caged memory variable in move");
            if(!symbols[idx].caged)return fail("move(cage(...)) requires a caged memory block");
            p++;
            if(!expect(T_RPAREN,"')' after variable")||!expect(T_RPAREN,"')' after cage(...)"))return false;
            if(cur().type==T_SEMI)p++;
            pending_subcage_var=idx;
            return true;
        }

        // 5. subcage; (transfers custody from runtime cage to programmer manual control)
        if(cur().type==T_SUBCAGE){
            p++;
            if(cur().type==T_SEMI)p++;
            if(pending_subcage_var<0)return fail("'subcage;' requires a preceding move(cage(...));");
            symbols[pending_subcage_var].subcaged=true;
            pending_subcage_var=-1;
            return true;
        }

        // 6. release(cage(name)); or release(subcage(name));
        if(cur().type==T_RELEASE){
            p++;
            if(!expect(T_LPAREN,"'(' after release"))return false;
            if(cur().type!=T_CAGE && cur().type!=T_SUBCAGE)return fail("expected 'cage' or 'subcage' inside release(...)");
            p++;
            if(!expect(T_LPAREN,"'(' before variable name")||cur().type!=T_IDENT)return fail("expected variable name inside release(...)");
            std::string name=cur().text;int idx=find_var(name);
            if(idx<0)return fail("unknown memory variable in release");
            p++;
            if(!expect(T_RPAREN,"')'")||!expect(T_RPAREN,"')'"))return false;
            if(cur().type==T_SEMI)p++;
            emit_cage_release(idx);
            symbols[idx].caged=false;
            symbols[idx].subcaged=false;
            return true;
        }

        if(cur().type==T_UNCLASSIFIED){
            p++;
            if(cur().type==T_IDENT && cur().text=="char") p++;
            if(cur().type!=T_IDENT)return fail("expected variable name after unclassified type");
            std::string name=cur().text; p++;
            if(cur().type==T_LPAREN){ p++; if(cur().type==T_RPAREN) p++; }
            if(cur().type==T_EQUALS){ p++; if(!expr())return false; }
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(name,false);if(idx<0)return false;store(idx);return true;
        }

        if(cur().type==T_IDENT&&find_table(cur().text)>=0&&p+1<t.size()&&t[p+1].type==T_PLUS){
            std::vector<int> terms;
            while(true){
                if(cur().type!=T_IDENT||find_table(cur().text)<0)return fail("expected a data table name in expression");
                terms.push_back(find_table(cur().text));p++;
                if(cur().type==T_PLUS){p++;continue;}
                break;
            }
            if(cur().type==T_SEMI)p++;
            return emit_eval(terms);
        }

        if(cur().type==T_NUMBER && p+1<t.size() && t[p+1].type==T_COMMA){
            int row_line=cur().line;
            std::vector<unsigned long> values;
            while(cur().line==row_line && cur().type==T_NUMBER){
                char *end=nullptr;
                unsigned long v=strtoul(cur().text.c_str(),&end,10);
                if(!end || *end!='\0' || v>0xffffffffUL)return fail("invalid value in character sequence");
                values.push_back(v);p++;
                if(cur().type==T_COMMA && cur().line==row_line){p++;continue;}
                break;
            }
            if(values.empty())return fail("expected values in character sequence");
            if(cur().type==T_SLASH && cur().line==row_line){p++;if(cur().type==T_IDENT && cur().text=="n" && cur().line==row_line)p++;}
            if(!sequence_mode)return fail("comma-separated character sequences are only valid in child functions");
            int idx=find_var("char");if(idx<0)return fail("character sequence requires 'char' in the primary function");
            auto it=named_functions.find("Character Translation");
            if(it==named_functions.end())return fail("character sequence requires func(\"Character Translation\"); in the primary function");
            for(size_t vi=0;vi<values.size();vi++){
                if(vi>0)write_string(" ");
                put8(code,0xB8);put32(code,(uint32_t)values[vi]);store(idx);
                put8(code,0xE8);named_calls.push_back({code.size(),"Character Translation"});put32(code,0);
            }
            write_string("\n");
            return true;
        }

        if(cur().type==T_LBRACE){
            size_t close=p+1;bool only_names=true;std::string name;
            while(close<t.size()&&t[close].type!=T_RBRACE){
                if(t[close].type!=T_IDENT){only_names=false;break;}
                if(!name.empty())name+=' ';name+=t[close].text;close++;
            }
            if(only_names&&close<t.size()&&t[close].type==T_RBRACE&&close+1<t.size()&&t[close+1].type==T_SEMI&&!name.empty()){
                p=close+2;
                if(sequence_mode && name=="Character Translation")return true;
                put8(code,0xE8);named_calls.push_back({code.size(),name});put32(code,0);return true;
            }
            p++;while(cur().type!=T_RBRACE){if(cur().type==T_EOF)return fail("missing '}'");if(!statement())return false;}p++;return true;
        }

        if(cur().type==T_FUNC){
            p++;if(!expect(T_LPAREN,"'(' after func")||cur().type!=T_STRING)return fail("func expects a quoted function name");
            std::string name=cur().text;p++;if(!expect(T_RPAREN,"')' after function name")||!expect(T_SEMI,"';' after func declaration"))return false;
            if(named_functions.find(name)!=named_functions.end())return fail("function name is already registered");
            named_functions[name]=code.size();in_named_function=true;return true;
        }
        if(cur().type==T_IF)return if_statement();
        if(cur().type==T_DURING)return during_statement();
        if(cur().type==T_ELSE)return fail("'else' without a matching 'if'");
        if(cur().type==T_ELIF)return elif_statement();
        if(cur().type==T_EXEC_PARENT){p++;return expect(T_SEMI,"';' after execparentcode");}
        if(cur().type==T_CONSTANT)return parse_constant_decl();

        // Assignment to existing variable or caged cell: name = (val); or name = val;
        if(cur().type==T_IDENT&&p+1<t.size()&&t[p+1].type==T_EQUALS){
            std::string name=cur().text;int idx=find_var(name);
            if(idx>=0){
                if(symbols[idx].constant)return fail("cannot modify a constant");
                p+=2;
                bool has_parens = (cur().type==T_LPAREN);
                if(has_parens) p++;
                if(!expr())return false;
                if(has_parens && !expect(T_RPAREN,"')' after assigned value"))return false;
                if(cur().type==T_SEMI)p++;
                if(symbols[idx].caged){
                    push();
                    load(idx);
                    store_cell_deref(idx);
                } else {
                    store(idx);
                }
                return true;
            }
        }

        // Manual subcage low-level write: raw_addr(name) = (val);
        if(cur().type==T_RAW_ADDR){
            p++;if(!expect(T_LPAREN,"'(' after raw_addr")||cur().type!=T_IDENT)return fail("expected variable inside raw_addr(...)");
            std::string name=cur().text;int idx=find_var(name);
            if(idx<0||!symbols[idx].subcaged)return fail("direct raw_addr writes are only permitted on memory moved into a subcage");
            p++;if(!expect(T_RPAREN,"')'")||!expect(T_EQUALS,"'=' after raw_addr(...)"))return false;
            bool has_parens=(cur().type==T_LPAREN);
            if(has_parens)p++;
            if(!expr())return false;
            if(has_parens && !expect(T_RPAREN,"')'"))return false;
            if(cur().type==T_SEMI)p++;
            push();load(idx);store_cell_deref(idx);
            return true;
        }

        if(cur().type==T_IDENT&&cur().text=="printf"){
            p++;if(!expect(T_LPAREN,"'(' after printf"))return false;
            if(cur().type!=T_STRING)return fail("printf expects a string literal");std::string s=cur().text;p++;
            if(!expect(T_RPAREN,"')' after printf"))return false;
            if(cur().type==T_SEMI)p++;
            return print_interpolated(s);
        }

        if(cur().type==T_IDENT&&cur().text=="os"&&p+2<t.size()&&
           t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="changedir")
            return os_changedir_statement();

        if(cur().type==T_IDENT&&cur().text=="skim")
            return skim_statement();

        if(cur().type==T_RETURN){
            p++;
            if(cur().type==T_LBRACE){
                p++;
                while(cur().type!=T_RBRACE && cur().type!=T_EOF){
                    if(cur().type==T_IDENT){
                        std::string name=cur().text; p++;
                        if(cur().type==T_LPAREN && p+1<t.size() && t[p+1].type==T_RPAREN) p+=2;
                        int idx=find_var(name);
                        if(idx>=0) load(idx);
                    } else if(cur().type==T_NUMBER || cur().type==T_CHARLIT){
                        if(!expr())return false;
                    }
                    if(cur().type==T_COMMA) p++;
                }
                if(cur().type==T_RBRACE) p++;
            }
            else if(cur().type==T_SEMI||cur().type==T_RBRACE||cur().type==T_EOF){put8(code,0x31);put8(code,0xC0);}
            else if(!expr())return false;
            if(cur().type==T_SEMI)p++;

            if(in_named_function){
                put8(code,0xC3);
            } else if(is_final_decl){
                // Final declaration: auto-reclaim any remaining automated cage cells, then exit with rax
                push();
                emit_auto_cage_cleanup();
                pop();
                put8(code,0x48);put8(code,0x89);put8(code,0xC7);put8(code,0xB8);put32(code,60);syscall();
            } else {
                // Non-final declaration: jump to the end of this int block so Primary -> Child -> Subint -> Subchild continues
                decl_exit_jumps.push_back(jmp(0xE9));
            }
            return true;
        }

        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_LPAREN&&t[p+2].type==T_RPAREN&&t[p+3].type==T_PLUS_EQ){
            std::string name=cur().text;p+=4;int idx=find_var(name);
            if(idx<0){std::string m="cannot edit undefined variable '"+name+"'";return fail(m.c_str());}
            if(symbols[idx].constant){std::string m="cannot edit constant '"+name+"'";return fail(m.c_str());}
            if(!expr())return false;
            if(symbols[idx].caged){
                push();load_cell_deref(idx);mov_rcx_rax();pop();put8(code,0x48);put8(code,0x01);put8(code,0xC8);
                push();load(idx);store_cell_deref(idx);
            } else {
                push();load(idx);mov_rcx_rax();pop();put8(code,0x48);put8(code,0x01);put8(code,0xC8);store(idx);
            }
            if(cur().type==T_SEMI)p++;
            return true;
        }

        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_LPAREN&&t[p+2].type==T_RPAREN&&t[p+3].type==T_EQUALS){
            std::string name=cur().text;p+=4;if(!expr())return false;if(cur().type==T_SEMI)p++;
            int existing=find_current_var(name);if(existing>=0)return fail("variable is already declared in this int");
            int idx=declare_var(name,false);if(idx<0)return false;store(idx);return true;
        }

        if(cur().type==T_IDENT&&cur().text.rfind("edit_",0)==0&&p+3<t.size()&&t[p+1].type==T_LPAREN&&t[p+2].type==T_RPAREN&&t[p+3].type==T_COLON){
            std::string name=cur().text.substr(5);p+=4;int idx=find_var(name);
            if(idx<0){std::string m="cannot edit undefined variable '"+name+"'";return fail(m.c_str());}
            if(symbols[idx].constant){std::string m="cannot edit constant '"+name+"'";return fail(m.c_str());}
            if(!expr())return false;if(cur().type==T_SEMI)p++;
            if(symbols[idx].caged){push();load(idx);store_cell_deref(idx);}
            else store(idx);
            return true;
        }

        if(cur().type==T_IDENT){std::string m="unknown statement or function '"+cur().text+"'";return fail(m.c_str());}
        return fail("unexpected token in int body");
    }

    bool compile_body(const std::vector<Token>&body,int scope,bool final_block){
        active_scope=scope;t=body;p=0;
        is_final_decl=final_block;
        decl_exit_jumps.clear();
        while(cur().type!=T_EOF){if(!statement())return false;}
        for(size_t j:decl_exit_jumps) patch_here(j);
        decl_exit_jumps.clear();
        return true;
    }

    static std::vector<Token> body_tokens(const std::vector<Token>&all,size_t open,size_t close){std::vector<Token> v;for(size_t i=open+1;i<close;i++)v.push_back(all[i]);v.push_back({T_EOF,"",all[close].line,0});return v;}

    bool program(){
        std::vector<Token> all=t;std::vector<Declaration> decls;size_t i=0;int primary=-1;
        while(i<all.size()&&all[i].type!=T_EOF){
            if(all[i].type!=T_INT)return fail("expected 'int' declaration at top level");int line=all[i].line;i++;
            if(i>=all.size()||all[i].type!=T_IDENT)return fail("expected a name after 'int'");std::string name=all[i++].text;
            if(i>=all.size()||all[i].type!=T_LPAREN)return fail("expected '(' after int name");i++;
            DeclRole role=ROLE_PRIMARY;
            if(i<all.size()&&(all[i].type==T_IDENT||all[i].type==T_UNCLASSIFIED)){std::string r=all[i++].text;if(r=="child")role=ROLE_CHILD;else if(r=="subint")role=ROLE_SUBINT;else if(r=="subchild")role=ROLE_SUBCHILD;else if(r=="unclassified")role=ROLE_UNCLASSIFIED;else return fail("unknown int declaration role");}
            if(i>=all.size()||all[i].type!=T_RPAREN)return fail("expected ')' after int declaration role");i++;
            if(i>=all.size()||all[i].type!=T_EQUALS)return fail("expected '=' after int declaration");i++;
            if(i>=all.size()||all[i].type!=T_LBRACE)return fail("expected '{' to begin int body");size_t open=i++;int depth=1;
            while(i<all.size()&&depth){if(all[i].type==T_LBRACE)depth++;else if(all[i].type==T_RBRACE)depth--;i++;}
            if(depth)return fail("missing '}' in int declaration");size_t close=i-1;
            Declaration d;d.name=name;d.role=role;d.body=body_tokens(all,open,close);d.scope=-1;d.line=line;decls.push_back(d);
            if(role==ROLE_PRIMARY){if(primary>=0)return fail("only one primary int with empty parentheses is allowed");primary=(int)decls.size()-1;}
        }
        if(primary<0)return fail("missing primary int declaration such as 'int main() = { ... }'");
        const std::string primary_name=decls[primary].name;
        {int tdepth=0;for(size_t k=0;k<all.size();k++){
            if(tdepth==0&&k+2<all.size()&&all[k].type==T_IDENT&&all[k+1].type==T_EQUALS&&all[k+2].type==T_LBRACE){tdepth=1;k+=2;continue;}
            if(tdepth>0){if(all[k].type==T_LBRACE)tdepth++;else if(all[k].type==T_RBRACE)tdepth--;continue;}
            if(all[k].type==T_COMMA){sequence_mode=true;break;}
        }}
        for(size_t d=0;d<decls.size();d++){
            if((int)d==primary)continue;
            if(decls[d].role==ROLE_CHILD&&decls[d].name!=primary_name){std::string m="child int name must match primary int '"+primary_name+"'";return fail(m.c_str());}
            if(decls[d].role==ROLE_SUBCHILD){bool found=false;for(const auto &candidate:decls)if(candidate.role==ROLE_SUBINT&&candidate.name==decls[d].name)found=true;if(!found){std::string m="subchild '"+decls[d].name+"' needs a matching subint";return fail(m.c_str());}}
        }
        scopes.push_back({-1});decls[primary].scope=0;
        for(size_t d=0;d<decls.size();d++)if((int)d!=primary&&decls[d].role!=ROLE_SUBCHILD){decls[d].scope=(int)scopes.size();int parent=0;scopes.push_back({parent});}
        for(size_t d=0;d<decls.size();d++)if(decls[d].role==ROLE_SUBCHILD){int parent=-1;for(size_t j=0;j<decls.size();j++)if(decls[j].role==ROLE_SUBINT&&decls[j].name==decls[d].name){parent=decls[j].scope;break;}decls[d].scope=(int)scopes.size();scopes.push_back({parent});}

        // Build ordered execution pipeline: Unclassified data declarations -> Primary -> Child -> Subint -> Subchild
        std::vector<size_t> exec_order;
        for(size_t d=0;d<decls.size();d++)if(decls[d].role==ROLE_UNCLASSIFIED)exec_order.push_back(d);
        exec_order.push_back((size_t)primary);
        for(size_t d=0;d<decls.size();d++)if(decls[d].role==ROLE_CHILD)exec_order.push_back(d);
        for(size_t d=0;d<decls.size();d++)if(decls[d].role==ROLE_SUBINT)exec_order.push_back(d);
        for(size_t d=0;d<decls.size();d++)if(decls[d].role==ROLE_SUBCHILD)exec_order.push_back(d);

        bool primary_has_named_func=false;
        for(size_t k=0;k+1<decls[primary].body.size();k++)if(decls[primary].body[k].type==T_FUNC){primary_has_named_func=true;break;}
        put8(code,0x55);put8(code,0x48);put8(code,0x89);put8(code,0xE5);put8(code,0x48);put8(code,0x81);put8(code,0xEC);frame_patch=code.size();put32(code,0);

        for(size_t step=0;step<exec_order.size();step++){
            size_t idx=exec_order[step];
            bool is_last=(step+1==exec_order.size());
            size_t skip_primary=0;
            if((int)idx==primary && primary_has_named_func) skip_primary=jmp(0xE9);
            if(!compile_body(decls[idx].body,decls[idx].scope,is_last))return false;
            if((int)idx==primary && primary_has_named_func){put8(code,0xC3);patch_here(skip_primary);in_named_function=false;}
        }

        emit_auto_cage_cleanup();
        exit_code(0);

        size_t helper=code.size();
        const uint8_t helper_code[]={
            0x53,0x41,0x54,0x41,0x55,0x48,0x83,0xEC,0x20,0x49,0x89,0xC4,0x45,0x31,0xED,0x4D,0x85,0xE4,0x79,0x09,0x41,0xBD,0x01,0x00,0x00,0x00,0x49,0xF7,0xDC,0x48,0x8D,0x74,0x24,0x1F,0xBB,0x0A,0x00,0x00,0x00,0x45,0x31,0xC0,0x4C,0x89,0xE0,0x31,0xD2,0x48,0xF7,0xF3,0x80,0xC2,0x30,0x88,0x16,0x48,0xFF,0xCE,0x49,0xFF,0xC0,0x49,0x89,0xC4,0x4D,0x85,0xE4,0x75,0xE5,0x45,0x85,0xED,0x74,0x09,0xC6,0x06,0x2D,0x48,0xFF,0xCE,0x49,0xFF,0xC0,0x48,0xFF,0xC6,0xB8,0x01,0x00,0x00,0x00,0xBF,0x01,0x00,0x00,0x00,0x4C,0x89,0xC2,0x0F,0x05,0x48,0x83,0xC4,0x20,0x41,0x5D,0x41,0x5C,0x5B,0xC3
        };
        code.insert(code.end(),helper_code,helper_code+sizeof(helper_code));
        for(const CallPatch &cp:int_calls){int32_t rel=(int32_t)(helper-(cp.at+4));for(int k=0;k<4;k++)code[cp.at+k]=(uint8_t)((uint32_t)rel>>(8*k));}
        auto emit_helper=[&](const uint8_t*b,size_t n,const std::vector<CallPatch>&calls){
            if(calls.empty())return;
            size_t at=code.size();code.insert(code.end(),b,b+n);
            for(const CallPatch &cp:calls){int32_t rel=(int32_t)(at-(cp.at+4));for(int k=0;k<4;k++)code[cp.at+k]=(uint8_t)((uint32_t)rel>>(8*k));}
        };
        emit_helper(readline_code,sizeof(readline_code),rl_calls);
        emit_helper(match_lit_code,sizeof(match_lit_code),ml_calls);
        emit_helper(match_set_code,sizeof(match_set_code),ms_calls);
        for(const NamedCallPatch &cp:named_calls){auto it=named_functions.find(cp.name);if(it==named_functions.end()){std::string m="call to unregistered function '"+cp.name+"'";return fail(m.c_str());}int32_t rel=(int32_t)(it->second-(cp.at+4));for(int k=0;k<4;k++)code[cp.at+k]=(uint8_t)((uint32_t)rel>>(8*k));}
        uint32_t frame=(uint32_t)(((symbols.size()*8+15)/16)*16);for(int k=0;k<4;k++)code[frame_patch+k]=(uint8_t)(frame>>(8*k));
        return true;
    }

    Bytes build_elf(){
        size_t input_off=0;
        if(uses_input){input_off=data.size();data.resize(data.size()+INPUT_MAX,0);}
        uint64_t code_addr=BASE+HDR,data_addr=code_addr+code.size();
        for(const Patch&pt:patches){
            size_t data_off=pt.data_off==INPUT_BUF?input_off:pt.data_off;
            int32_t d=(int32_t)((data_addr+data_off)-(code_addr+pt.at+4));
            for(int i=0;i<4;i++)code[pt.at+i]=(uint8_t)((uint32_t)d>>(8*i));
        }
        uint64_t total=HDR+code.size()+data.size();
        Bytes e;const uint8_t ident[16]={0x7F,'E','L','F',2,1,1,0,0,0,0,0,0,0,0,0};
        e.insert(e.end(),ident,ident+16);put16(e,2);put16(e,0x3E);put32(e,1);put64(e,code_addr);put64(e,64);put64(e,0);put32(e,0);put16(e,64);put16(e,56);put16(e,1);put16(e,64);put16(e,0);put16(e,0);put32(e,1);put32(e,5);put64(e,0);put64(e,BASE);put64(e,BASE);put64(e,total);put64(e,total);put64(e,0x1000);e.insert(e.end(),code.begin(),code.end());e.insert(e.end(),data.begin(),data.end());return e;
    }
};

int main(int argc,char**argv){if(argc==2){fprintf(stderr,"2BC: quote the output separator: ./2BC source.2b '>>' output\n");return 1;}if(argc!=4||strcmp(argv[2],">>")){fprintf(stderr,"usage: ./2BC <source.2b> '>>' <output>\n");return 1;}const char*src_path=argv[1],*out_path=argv[3];size_t len=strlen(src_path);if(len<3||strcmp(src_path+len-3,".2b")){fprintf(stderr,"2BC: source file must have a .2b extension\n");return 1;}std::string src;if(!read_file(src_path,src)){fprintf(stderr,"2BC: cannot open '%s'\n",src_path);return 1;}LexResult lr=lex(src,src_path);if(lr.errors){fprintf(stderr,"%d error(s); not compiling.\n",lr.errors);return 1;}Compiler c(lr.tokens,src_path);if(!c.program())return 1;Bytes elf=c.build_elf();FILE*f=fopen(out_path,"wb");if(!f){fprintf(stderr,"2BC: cannot write '%s'\n",out_path);return 1;}size_t wrote=fwrite(elf.data(),1,elf.size(),f);fclose(f);if(wrote!=elf.size()){fprintf(stderr,"2BC: write failed\n");return 1;}chmod(out_path,0755);printf("2BC: %s -> %s (%zu bytes)\n",src_path,out_path,elf.size());return 0;}
