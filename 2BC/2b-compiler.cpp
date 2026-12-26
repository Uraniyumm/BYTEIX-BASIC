#include "2b-lexer.cpp"
#include <stdint.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unordered_map>
#include <functional>
#include <map>
#include <cmath>
#include <cstring>
#include <algorithm>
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
    bool string_value=false;
    size_t string_len=0;
    bool dyn_string=false;
    bool is_bool=false;
    bool is_pointer=false;
};

struct Scope { int parent; };
enum DeclRole { ROLE_PRIMARY, ROLE_CHILD, ROLE_SUBINT, ROLE_SUBCHILD, ROLE_UNCLASSIFIED };
struct Table { std::string name; int scope; std::vector<std::string> texts; std::vector<long> values; bool numeric; size_t text_off, val_off; };
struct Slot { int table; int var; };

static const size_t INPUT_BUF = (size_t)-1;
static const size_t AFTER_BUF = (size_t)-2;
static const size_t INPUT_MAX = 256;

static const uint8_t readline_code[]={0x53,0x41,0x54,0x49,0x89,0xFC,0x31,0xDB,0x81,0xFB,0xFF,0x00,0x00,0x00,0x73,0x2F,0x49,0x8D,0x34,0x1C,0x31,0xC0,0x31,0xFF,0xBA,0x01,0x00,0x00,0x00,0x0F,0x05,0x48,0x83,0xF8,0x01,0x75,0x0D,0x41,0x0F,0xB6,0x04,0x1C,0x3C,0x0A,0x74,0x11,0xFF,0xC3,0xEB,0xD6,0x85,0xDB,0x75,0x09,0x41,0xC6,0x04,0x24,0x00,0x41,0x5C,0x5B,0xC3,0x85,0xDB,0x74,0x0A,0x41,0x80,0x7C,0x1C,0xFF,0x0D,0x75,0x02,0xFF,0xCB,0x41,0xC6,0x04,0x1C,0x00,0x41,0x5C,0x5B,0xC3};
static const uint8_t match_lit_code[]={0x4C,0x89,0xF7,0x8A,0x06,0x84,0xC0,0x74,0x0C,0x3A,0x07,0x75,0x11,0x48,0xFF,0xC6,0x48,0xFF,0xC7,0xEB,0xEE,0x49,0x89,0xFE,0xB8,0x01,0x00,0x00,0x00,0xC3,0x31,0xC0,0xC3};
static const uint8_t match_set_code[]={0x31,0xC9,0x80,0x3E,0x00,0x74,0x30,0xFF,0xC1,0x4C,0x89,0xF7,0x49,0x89,0xF0,0x41,0x8A,0x00,0x84,0xC0,0x74,0x1B,0x3A,0x07,0x75,0x08,0x49,0xFF,0xC0,0x48,0xFF,0xC7,0xEB,0xED,0x80,0x3E,0x00,0x74,0x05,0x48,0xFF,0xC6,0xEB,0xF6,0x48,0xFF,0xC6,0xEB,0xD1,0x49,0x89,0xFE,0x89,0xC8,0xC3,0x31,0xC0,0xC3};

static const uint8_t cany_code[]={0x8A,0x06,0x84,0xC0,0x74,0x2F,0x45,0x31,0xC0,0x49,0x39,0xC8,0x73,0x1C,0x4E,0x8B,0x0C,0xC7,0x4D,0x01,0xD9,0x41,0x8A,0x11,0x84,0xD2,0x74,0x09,0x38,0xC2,0x74,0x0F,0x49,0xFF,0xC1,0xEB,0xF0,0x49,0xFF,0xC0,0xEB,0xDF,0x48,0xFF,0xC6,0xEB,0xD1,0xB8,0x01,0x00,0x00,0x00,0xC3,0x31,0xC0,0xC3};

struct Declaration { std::string name; DeclRole role; std::vector<Token> body; int scope; int line; };
struct ArrayDef {
    std::string name, type; int scope; size_t count_off, items_off, lengths_off;
    size_t count, capacity; std::vector<std::string> strings; std::vector<long long> numbers;
};
struct TypeField { std::string name, type; std::vector<std::string> strings; std::vector<long long> numbers; };
struct TypeDef { std::string name, parent, kind; std::vector<TypeField> fields; };
struct EnumDef { std::string name; std::vector<std::string> members; };
struct SwitchDef { std::string name; std::vector<std::string> labels; };

// Compiler struct
struct Compiler {
    std::vector<Token> t; const char *file; size_t p=0;
    Bytes code, data; std::vector<Patch> patches; std::vector<CallPatch> int_calls; std::vector<NamedCallPatch> named_calls; std::unordered_map<std::string,size_t> named_functions;
    std::vector<Symbol> symbols; std::vector<Scope> scopes; int active_scope=0;
    size_t frame_patch=0;
    int last_manifested_var=-1;
    int pending_subcage_var=-1;
    bool in_named_function=false;
    int ns_block_level=-1;                       // block_depth of the namespace body being compiled (-1 = none)
    std::vector<EnumDef> enums; std::vector<SwitchDef> switches;
    std::unordered_map<std::string,int> namespaces; // namespace name -> scope index
    bool is_final_decl=false;
    std::vector<size_t> decl_exit_jumps;
    bool sequence_mode=false;
    std::vector<Table> tables; std::vector<Slot> last_slots; int cap_counter=0;
    std::vector<ArrayDef> arrays; std::vector<TypeDef> types;
    std::vector<CallPatch> rl_calls, ml_calls, ms_calls, cany_calls; bool uses_input=false, uses_after=false; int block_depth=0;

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
    // find_var, plus Namespace.name lookups
    int resolve_var(const std::string&n) const {
        int i=find_var(n);if(i>=0)return i;
        size_t dot=n.find('.');if(dot==std::string::npos)return -1;
        auto it=namespaces.find(n.substr(0,dot));if(it==namespaces.end())return -1;
        std::string rest=n.substr(dot+1);
        for(int k=(int)symbols.size()-1;k>=0;k--)if(symbols[k].scope==it->second&&symbols[k].name==rest)return k;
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
    int find_array(const std::string &name) const {
        for (int i=(int)arrays.size()-1;i>=0;i--) if(arrays[i].scope==active_scope&&arrays[i].name==name)return i;
        for (int i=(int)arrays.size()-1;i>=0;i--) if(arrays[i].scope==0&&arrays[i].name==name)return i;
        return -1;
    }
    int find_type(const std::string &name) const {
        for(int i=(int)types.size()-1;i>=0;i--)if(types[i].name==name)return i;
        return -1;
    }
    void emit_data_base_r11(){lea_data(0x4C,0x1D,0);}
    void emit_mov_rax_data(size_t off){put8(code,0x49);put8(code,0x8B);put8(code,0x83);put32(code,(uint32_t)off);}
    void emit_mov_data_rax(size_t off){put8(code,0x49);put8(code,0x89);put8(code,0x83);put32(code,(uint32_t)off);}
    void emit_mov_rcx_data(size_t off){put8(code,0x49);put8(code,0x8B);put8(code,0x8B);put32(code,(uint32_t)off);}
    void emit_mov_data_rcx(size_t off){put8(code,0x49);put8(code,0x89);put8(code,0x8B);put32(code,(uint32_t)off);}
    // ---- enum / switch / Namespace (condata.2b, namespace.2b concepts) ----
    bool find_enum_member(const std::string&n,std::string&text) const {
        for(const EnumDef&e:enums)for(const std::string&m:e.members)if(m==n){text=m;return true;}
        return false;
    }
    bool is_case_label(const std::string&n) const {
        for(const SwitchDef&sw:switches)for(const std::string&l:sw.labels)if(l==n)return true;
        return false;
    }
    // Resolves {Member}, {Enum[N]} (literal N) and {CaseLabel} inside a string literal at compile time.
    // A case label expands to its own text and is queued in `calls`, so the case runs where the string is used.
    std::string expand_static_refs(const std::string&str,std::vector<std::string>&calls) const {
        std::string out;size_t pos=0;
        while(pos<str.size()){
            size_t open=str.find('{',pos);
            if(open==std::string::npos){out+=str.substr(pos);break;}
            size_t close=str.find('}',open+1);
            if(close==std::string::npos){out+=str.substr(pos);break;}
            out+=str.substr(pos,open-pos);
            std::string name=str.substr(open+1,close-open-1),text;
            bool done=false;
            if(resolve_var(name)<0){
                if(find_enum_member(name,text))done=true;
                else if(is_case_label(name)){text=name;calls.push_back(name);done=true;}
                else{
                    size_t br=name.find('[');
                    if(br!=std::string::npos&&name.back()==']'){
                        std::string en=name.substr(0,br),num=name.substr(br+1,name.size()-br-2);
                        bool digits=!num.empty();for(char c:num)if(c<'0'||c>'9')digits=false;
                        if(digits)for(const EnumDef&e:enums)if(e.name==en){
                            size_t k=strtoul(num.c_str(),nullptr,10);
                            if(k>=1&&k<=e.members.size()){text=e.members[k-1];done=true;}
                            break;
                        }
                    }
                }
            }
            out+=done?text:str.substr(open,close-open+1);
            pos=close+1;
        }
        return out;
    }
    // enum("Flavor") = ("Chocolate", "Vanilla");   {Flavor[1]} and {Vanilla} give the member's text.
    bool parse_enum_decl(){
        p++; // enum
        if(!expect(T_LPAREN,"'(' after enum"))return false;
        if(cur().type!=T_STRING)return fail("enum expects a quoted name");
        std::string name=cur().text;p++;
        if(!expect(T_RPAREN,"')' after enum name")||!expect(T_EQUALS,"'=' after enum name")||!expect(T_LPAREN,"'(' before enum members"))return false;
        EnumDef e;e.name=name;
        while(cur().type!=T_RPAREN){
            if(cur().type==T_EOF)return fail("missing ')' in enum");
            if(cur().type==T_COMMA){p++;continue;}
            if(cur().type!=T_STRING)return fail("enum members are quoted strings");
            e.members.push_back(cur().text);p++;
        }
        p++;if(cur().type==T_SEMI)p++;
        if(e.members.empty())return fail("enum must contain at least one member");
        if(e.members.size()>64)return fail("enum has too many members (64 maximum)");
        for(const EnumDef&o:enums)if(o.name==name)return fail("enum is already declared");
        for(const auto&old:arrays)if(old.scope==active_scope&&old.name==name)return fail("an array with this name is already declared");
        // also kept as a string array, so {Name[i]} works with runtime indexes
        ArrayDef a;a.name=name;a.type="string";a.scope=active_scope;a.capacity=64;a.strings=e.members;a.count=e.members.size();
        a.count_off=data.size();put64(data,a.count);
        std::vector<uint64_t> string_offsets;
        for(const std::string&item:a.strings){size_t off=data.size();data.insert(data.end(),item.begin(),item.end());data.push_back(0);string_offsets.push_back(off);}
        a.items_off=data.size();
        for(size_t i=0;i<a.capacity;i++)put64(data,i<a.count?string_offsets[i]:0);
        a.lengths_off=data.size();
        for(size_t i=0;i<a.capacity;i++)put64(data,i<a.count?a.strings[i].size():0);
        arrays.push_back(a);enums.push_back(e);return true;
    }
    // switch("Days") = { "Sunday" do; ... enddo; "Monday" do; ... enddo; }
    // Each case is a named block; {Label} (statement or inside a string initializer) runs it.
    bool parse_switch(){
        p++; // switch
        if(!expect(T_LPAREN,"'(' after switch"))return false;
        if(cur().type!=T_STRING)return fail("switch expects a quoted name");
        SwitchDef sw;sw.name=cur().text;p++;
        if(!expect(T_RPAREN,"')' after switch name")||!expect(T_EQUALS,"'=' after switch name")||!expect(T_LBRACE,"'{' to begin switch body"))return false;
        while(cur().type!=T_RBRACE){
            if(cur().type==T_EOF)return fail("missing '}' to close switch");
            if(cur().type==T_SEMI||cur().type==T_COMMA){p++;continue;}
            if(cur().type!=T_STRING)return fail("each switch case starts with a quoted label");
            std::string label=cur().text;p++;
            if(named_functions.find(label)!=named_functions.end()||is_case_label(label)){std::string m="case label '"+label+"' is already registered";return fail(m.c_str());}
            if(!accept_do())return fail("expected 'do;' after the switch case label");
            size_t skip=jmp(0xE9);named_functions[label]=code.size();block_depth++;
            if(!do_block())return false;
            if(cur().type!=T_ENDDO)return fail("expected 'enddo' to close the switch case");
            p++;if(cur().type==T_SEMI)p++;
            block_depth--;put8(code,0x31);put8(code,0xC0);put8(code,0xC3);patch_here(skip);
            sw.labels.push_back(label);
        }
        p++;if(cur().type==T_SEMI)p++;
        if(sw.labels.empty())return fail("switch must contain at least one case");
        switches.push_back(sw);return true;
    }
    // Namespace("Player") = { ... }   Its body runs when it is invoked ({Player}; or return {Player}),
    // including every func inside it. Names inside are reachable as Player.name from outside.
    bool parse_namespace(){
        p++; // Namespace
        if(!expect(T_LPAREN,"'(' after Namespace"))return false;
        if(cur().type!=T_STRING)return fail("Namespace expects a quoted name");
        std::string name=cur().text;p++;
        if(!expect(T_RPAREN,"')' after Namespace name")||!expect(T_EQUALS,"'=' after Namespace name")||!expect(T_LBRACE,"'{' to begin Namespace body"))return false;
        if(named_functions.find(name)!=named_functions.end()||namespaces.count(name))return fail("Namespace name is already registered");
        int ns=(int)scopes.size();scopes.push_back({active_scope});
        namespaces[name]=ns;
        const int saved_scope=active_scope,saved_level=ns_block_level;
        active_scope=ns;
        size_t skip=jmp(0xE9);named_functions[name]=code.size();
        block_depth++;ns_block_level=block_depth;
        while(cur().type!=T_RBRACE){
            if(cur().type==T_EOF)return fail("missing '}' to close Namespace");
            size_t old=p;if(!statement())return false;
            if(p==old)return fail("compiler made no progress in Namespace body");
        }
        p++;if(cur().type==T_SEMI)p++;
        block_depth--;ns_block_level=saved_level;active_scope=saved_scope;
        put8(code,0x31);put8(code,0xC0);put8(code,0xC3);patch_here(skip);
        return true;
    }
    // ---- pointers: name(pointer) = [&x];  y*p = [pX]; ----
    // &var, or a variable that is already a pointer; leaves the address in rax.
    bool pointer_source(){
        if(cur().type==T_AMPERSAND)return factor();
        if(cur().type==T_IDENT){
            int i=find_var(cur().text);
            if(i>=0&&symbols[i].is_pointer){p++;load(i);return true;}
        }
        return fail("a pointer must be set from &variable or from another pointer");
    }
    // y*p = [pX];  makes y a pointer (declaring it if needed) holding the address in pX.
    bool parse_to_pointer(){
        std::string name=cur().text;p+=4; // y * p =
        if(!expect(T_LBRACKET,"'[' before pointer value"))return false;
        if(!pointer_source())return false;
        if(!expect(T_RBRACKET,"']' after pointer value"))return false;
        if(cur().type==T_SEMI)p++;
        int idx=find_var(name);
        if(idx>=0&&symbols[idx].constant)return fail("cannot modify a constant");
        if(idx<0){idx=declare_var(name,false);if(idx<0)return false;}
        symbols[idx].is_pointer=true;symbols[idx].is_bool=false;store(idx);return true;
    }
    // ---- bool values, array element modify/remove (values.2b concept) ----
    void emit_normalize_bool(){ // rax = (rax != 0)
        put8(code,0x48);put8(code,0x85);put8(code,0xC0);
        put8(code,0x0F);put8(code,0x95);put8(code,0xC0);
        put8(code,0x48);put8(code,0x0F);put8(code,0xB6);put8(code,0xC0);
    }
    // In: rax = 1-based element index. Out: rax = 0-based index, r11 = data base.
    // Returns the jump that is taken when the index is out of range.
    size_t emit_elem_bounds(const ArrayDef&a){
        put8(code,0x48);put8(code,0x83);put8(code,0xE8);put8(code,1);
        emit_data_base_r11();
        put8(code,0x49);put8(code,0x3B);put8(code,0x83);put32(code,(uint32_t)a.count_off); // cmp rax,[count]
        return jmp(0x0F,0x83);
    }
    // Removes the element whose 1-based index is in rax; later elements shift down at runtime.
    void emit_array_remove(const ArrayDef&a){
        size_t skip=emit_elem_bounds(a);
        put8(code,0x49);put8(code,0x8B);put8(code,0x8B);put32(code,(uint32_t)a.count_off); // mov rcx,[count]
        put8(code,0x48);put8(code,0xFF);put8(code,0xC9);                                   // dec rcx
        put8(code,0x49);put8(code,0x89);put8(code,0x8B);put32(code,(uint32_t)a.count_off); // mov [count],rcx
        size_t head=code.size();
        put8(code,0x48);put8(code,0x39);put8(code,0xC8);                                   // cmp rax,rcx
        size_t done=jmp(0x0F,0x83);
        for(int pass=0;pass<2;pass++){
            size_t base=pass?a.lengths_off:a.items_off;
            put8(code,0x49);put8(code,0x8B);put8(code,0x94);put8(code,0xC3);put32(code,(uint32_t)(base+8)); // mov rdx,[r11+rax*8+base+8]
            put8(code,0x49);put8(code,0x89);put8(code,0x94);put8(code,0xC3);put32(code,(uint32_t)base);     // mov [r11+rax*8+base],rdx
        }
        put8(code,0x48);put8(code,0xFF);put8(code,0xC0);                                   // inc rax
        size_t back=jmp(0xE9);patch_to(back,head);
        patch_here(done);patch_here(skip);
    }
    // modify.flag(bool, False);  modify.arr[i](null);  modify.arr[i]("text");  modify.nums[i](expr);
    bool parse_modify_dot(){
        p+=2; // modify .
        if(cur().type!=T_IDENT)return fail("expected a variable or array name after 'modify.'");
        std::string name=cur().text;p++;
        if(cur().type==T_LBRACKET){
            int ai=find_array(name);
            if(ai<0){std::string m="unknown array '"+name+"' in modify";return fail(m.c_str());}
            p++;if(!expr())return false;
            if(!expect(T_RBRACKET,"']' after array index"))return false;
            if(!expect(T_LPAREN,"'(' before the new element value"))return false;
            const bool is_str=(arrays[ai].type=="string");
            bool is_null=false,is_lit=false;std::string lit;
            if(cur().type==T_IDENT&&cur().text=="null"&&find_var("null")<0){is_null=true;p++;}
            else if(cur().type==T_STRING){
                if(!is_str)return fail("cannot store a string in a numeric array");
                is_lit=true;lit=cur().text;p++;
            } else {
                if(is_str)return fail("a string array element can only be set to null or a quoted string");
                push();if(!expr())return false;mov_rcx_rax();pop(); // rcx = value, rax = index
            }
            if(!expect(T_RPAREN,"')' after the new element value"))return false;
            if(cur().type==T_SEMI)p++;
            ArrayDef &a=arrays[ai];
            size_t skip=emit_elem_bounds(a);
            if(is_str){
                size_t off=add_cstr(is_lit?lit:std::string());
                put8(code,0x48);put8(code,0xB9);put64(code,off);
                put8(code,0x49);put8(code,0x89);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.items_off);
                put8(code,0x48);put8(code,0xB9);put64(code,is_lit?lit.size():0);
                put8(code,0x49);put8(code,0x89);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.lengths_off);
            } else {
                if(is_null){put8(code,0x31);put8(code,0xC9);}
                put8(code,0x49);put8(code,0x89);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.items_off);
            }
            patch_here(skip);return true;
        }
        int idx=find_var(name);
        if(idx<0){std::string m="unknown variable '"+name+"' in modify";return fail(m.c_str());}
        if(symbols[idx].constant)return fail("cannot modify a constant");
        if(!expect(T_LPAREN,"'(' after the variable name in modify"))return false;
        if(cur().type!=T_IDENT)return fail("expected a type (bool or num) inside modify.name(...)");
        std::string ty=cur().text;p++;
        if(ty!="bool"&&ty!="num")return fail("modify.name(...) supports the types bool and num");
        if(!expect(T_COMMA,"',' after the type in modify"))return false;
        if(!expr())return false;
        if(!expect(T_RPAREN,"')' after the new value"))return false;
        if(cur().type==T_SEMI)p++;
        if(ty=="bool"){
            if(!symbols[idx].is_bool){std::string m="'"+name+"' is not a bool";return fail(m.c_str());}
            emit_normalize_bool();
        } else if(symbols[idx].is_bool||symbols[idx].string_value){std::string m="'"+name+"' is not a number";return fail(m.c_str());}
        if(symbols[idx].caged){push();load(idx);store_cell_deref(idx);}
        else store(idx);
        return true;
    }
    // cage.remove.from_memory(arr[i]);  drops the element and closes the gap
    bool parse_cage_remove(){
        if(!(p+4<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="remove"&&
             t[p+3].type==T_DOT&&t[p+4].type==T_IDENT&&t[p+4].text=="from_memory"))
            return fail("expected cage.remove.from_memory(array[index])");
        p+=5;
        if(!expect(T_LPAREN,"'(' after cage.remove.from_memory"))return false;
        if(cur().type!=T_IDENT)return fail("expected an array element such as names[1] inside cage.remove.from_memory(...)");
        std::string name=cur().text;int ai=find_array(name);
        if(ai<0){std::string m="unknown array '"+name+"' in cage.remove.from_memory";return fail(m.c_str());}
        p++;
        if(!expect(T_LBRACKET,"'[' before the element index")||!expr()||!expect(T_RBRACKET,"']' after the element index"))return false;
        if(!expect(T_RPAREN,"')' after cage.remove.from_memory argument"))return false;
        if(cur().type==T_SEMI)p++;
        emit_array_remove(arrays[ai]);return true;
    }
    bool parse_typed_array_decl(){
        std::string name=cur().text; p++;
        if(!expect(T_LPAREN,"'(' after array name")||cur().type!=T_IDENT)return fail("expected array element type (string or num)");
        std::string type=cur().text;p++;
        if(!expect(T_RPAREN,"')' after array element type")||!expect(T_EQUALS,"'=' after array type"))return false;
        if(type=="pointer"){ // name(pointer) = [&x];
            if(!expect(T_LBRACKET,"'[' before pointer value"))return false;
            if(!pointer_source())return false;
            if(!expect(T_RBRACKET,"']' after pointer value"))return false;
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(name,false);if(idx<0)return false;
            symbols[idx].is_pointer=true;store(idx);return true;
        }
        if(type=="bool"){ // name(bool) = (True);
            if(!expr())return false;
            emit_normalize_bool();
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(name,false);if(idx<0)return false;
            symbols[idx].is_bool=true;store(idx);return true;
        }
        if(type!="string"&&type!="num"&&type!="float")return fail("array type must be string, num, or float");
        ArrayDef a; a.name=name;a.type=type;a.scope=active_scope;a.count=0;a.capacity=64;
        for(const auto &old:arrays)if(old.scope==active_scope&&old.name==name)return fail("array already declared in this scope");
        if(type=="string"){
            if(!expect(T_LPAREN,"'(' before string array values"))return false;
            while(cur().type!=T_RPAREN){
                if(cur().type==T_COMMA){p++;continue;}
                if(cur().type!=T_STRING)return fail("string arrays contain quoted strings");
                a.strings.push_back(cur().text);p++;
            }
            p++;
        } else {
            if(!expect(T_LBRACKET,"'[' before numeric array values"))return false;
            while(cur().type!=T_RBRACKET){
                if(cur().type==T_COMMA){p++;continue;}
                if(type=="float"&&cur().type==T_NUMBER&&p+2<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_NUMBER){std::string literal=cur().text+"."+t[p+2].text;double d=strtod(literal.c_str(),nullptr);uint64_t bits=0;memcpy(&bits,&d,sizeof(bits));a.numbers.push_back((long long)bits);p+=3;continue;}
                if(cur().type!=T_NUMBER&&cur().type!=T_CHARLIT)return fail("numeric array values must be compile-time numbers");
                long long v=strtoll(cur().text.c_str(),nullptr,0);a.numbers.push_back(v);p++;
            }
            p++;
        }
        if(cur().type==T_SEMI)p++;
        a.count=(type=="string")?a.strings.size():a.numbers.size();
        if(a.count==0)return fail("array must contain at least one element");
        // A single initializer is a typed scalar; multiple values form an array.
        // String scalars are Symbols so ordinary variable lookup and interpolation
        // can resolve them. Multiple string initializers remain string arrays.
        if(type=="string"&&a.count==1){
            int idx=declare_var(name,false);
            if(idx<0)return false;
            std::vector<std::string> calls;
            std::string value=expand_static_refs(a.strings[0],calls);
            for(const std::string&c:calls){put8(code,0xE8);named_calls.push_back({code.size(),c});put32(code,0);}
            size_t off=add_cstr(value);
            lea_data(0x48,0x05,off);
            store(idx);
            symbols[idx].string_value=true;
            symbols[idx].string_len=value.size();
            return true;
        }
        if(type!="string"&&a.count==1){
            int idx=declare_var(name,false);
            if(idx<0)return false;
            put8(code,0x48);put8(code,0xB8);put64(code,(uint64_t)a.numbers[0]);
            store(idx);
            return true;
        }
        a.count_off=data.size();put64(data,a.count);
        std::vector<uint64_t> string_offsets;
        if(type=="string"){
            for(const std::string &item:a.strings){size_t off=data.size();data.insert(data.end(),item.begin(),item.end());data.push_back(0);string_offsets.push_back(off);}
        }
        a.items_off=data.size();
        for(size_t i=0;i<a.capacity;i++){
            uint64_t value=0;
            if(i<a.count)value=(type=="string")?string_offsets[i]:(uint64_t)a.numbers[i];
            put64(data,value);
        }
        a.lengths_off=data.size();
        for(size_t i=0;i<a.capacity;i++)put64(data,i<a.count&&type=="string"?a.strings[i].size():0);
        arrays.push_back(a);return true;
    }
    bool parse_type_definition(){
        std::string kind=cur().text;p++;
        if(cur().type!=T_IDENT)return fail("expected type name after struct/class");
        TypeDef td;td.name=cur().text;td.kind=kind;p++;
        if(kind=="subclass"){
            if(!expect(T_LPAREN,"'(' after subclass name")||cur().type!=T_IDENT)return fail("expected parent class name");
            td.parent=cur().text;int parent=find_type(td.parent);if(parent<0||types[parent].kind!="class"&&types[parent].kind!="subclass")return fail("subclass parent must be a declared class");
            td.fields=types[parent].fields;p++;
            if(!expect(T_RPAREN,"')' after parent class"))return false;
        }
        if(!expect(T_EQUALS,"'=' after type name")||!expect(T_LBRACE,"'{' to begin type body"))return false;
        while(cur().type!=T_RBRACE&&cur().type!=T_EOF){
            if(cur().type==T_COMMA||cur().type==T_SEMI){p++;continue;}
            bool unclassified=(cur().type==T_UNCLASSIFIED);if(unclassified)p++;
            bool float_prefix=false;
            if(cur().type!=T_IDENT)return fail("expected a field/property name in type body");
            TypeField f;f.name=cur().text;p++;
            if(unclassified && f.name=="float" && cur().type==T_IDENT){float_prefix=true;f.name=cur().text;p++;}
            if(!expect(T_LPAREN,"'(' after field name")||cur().type!=T_IDENT)return fail("expected field type");
            f.type=cur().text;p++;if(float_prefix)f.type="float";
            if(!expect(T_RPAREN,"')' after field type")||!expect(T_EQUALS,"'=' after field type"))return false;
            if(f.type=="string"){
                if(!expect(T_LPAREN,"'(' before string field value"))return false;
                while(cur().type!=T_RPAREN){if(cur().type==T_COMMA){p++;continue;}if(cur().type!=T_STRING)return fail("string fields require quoted values");f.strings.push_back(cur().text);p++;}p++;
            } else if(f.type=="num"||f.type=="float"){
                if(!expect(T_LBRACKET,"'[' before numeric field value"))return false;
                while(cur().type!=T_RBRACKET){if(cur().type==T_COMMA){p++;continue;}if(cur().type==T_LBRACE&&p+3<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="num"&&t[p+3].type==T_RBRACE){f.numbers.push_back(0);p+=4;continue;}if(cur().type!=T_NUMBER&&cur().type!=T_CHARLIT)return fail("numeric fields require numeric values or {.num}");f.numbers.push_back(strtoll(cur().text.c_str(),nullptr,0));p++;}p++;
            } else return fail("field type must be string, num, or float");
            if(cur().type==T_SEMI)p++;
            auto it=std::find_if(td.fields.begin(),td.fields.end(),[&](const TypeField&x){return x.name==f.name;});
            if(it==td.fields.end())td.fields.push_back(f);else *it=f; // subclass property override
        }
        if(!expect(T_RBRACE,"'}' to close type body"))return false;
        if(cur().type==T_SEMI)p++;
        if(find_type(td.name)>=0)return fail("type is already declared");types.push_back(td);return true;
    }
    bool parse_class_instance(){
        std::string type_name=cur().text;int ti=find_type(type_name);if(ti<0||types[ti].kind!="class"&&types[ti].kind!="subclass")return false;p++;
        if(cur().type!=T_IDENT)return fail("expected class instance name");std::string instance=cur().text;p++;
        if(!expect(T_EQUALS,"'=' after class instance")||!expect(T_LBRACE,"'{' before class initializer"))return false;
        std::vector<Token> vals;while(cur().type!=T_RBRACE){if(cur().type==T_EOF)return fail("missing '}' in class initializer");if(cur().type==T_COMMA){p++;continue;}vals.push_back(cur());p++;}p++;if(cur().type==T_SEMI)p++;
        size_t vi=0;for(const TypeField&f:types[ti].fields){std::string full=instance+"."+f.name;int idx=declare_var(full,false);if(idx<0)return false;
            if(f.type=="string"){
                std::string value=!f.strings.empty()?f.strings[0]:"";
                if(vi<vals.size()&&vals[vi].type==T_STRING){value=vals[vi].text;vi++;}
                size_t off=add_cstr(value);lea_data(0x48,0x05,off);store(idx);symbols[idx].string_value=true;symbols[idx].string_len=value.size();
            } else {
                long long value=!f.numbers.empty()?f.numbers[0]:0;
                if(vi<vals.size()&&(vals[vi].type==T_NUMBER||vals[vi].type==T_CHARLIT)){value=strtoll(vals[vi].text.c_str(),nullptr,0);vi++;}
                put8(code,0x48);put8(code,0xB8);put64(code,(uint64_t)value);store(idx);
            }
        }
        if(vi<vals.size())return fail("too many values in class initializer");return true;
    }
    bool parse_struct_instance(){
        p++; // struct
        if(cur().type!=T_IDENT)return fail("expected struct type name");std::string type_name=cur().text;int ti=find_type(type_name);if(ti<0||types[ti].kind!="struct")return fail("unknown struct type");p++;
        if(cur().type!=T_IDENT)return fail("expected struct instance name");std::string instance=cur().text;p++;
        if(!expect(T_EQUALS,"'=' after struct instance")||!expect(T_LBRACE,"'{' before struct initializer"))return false;
        std::vector<Token> vals;
        while(cur().type!=T_RBRACE){if(cur().type==T_EOF)return fail("missing '}' in struct initializer");if(cur().type==T_COMMA){p++;continue;}vals.push_back(cur());p++;}
        p++;if(cur().type==T_SEMI)p++;
        const auto &fields=types[ti].fields;size_t vi=0;
        for(const TypeField&f:fields){std::string full=instance+"."+f.name;int idx=declare_var(full,false);if(idx<0)return false;
            if(vi<vals.size()&&vals[vi].type==T_STRING&&f.type=="string"){
                size_t off=add_cstr(vals[vi].text);lea_data(0x48,0x05,off);store(idx);symbols[idx].string_value=true;symbols[idx].string_len=vals[vi].text.size();vi++;
            } else if(f.type=="float"&&vi+2<vals.size()&&vals[vi].type==T_NUMBER&&vals[vi+1].type==T_DOT&&vals[vi+2].type==T_NUMBER){
                std::string literal=vals[vi].text+"."+vals[vi+2].text;double d=strtod(literal.c_str(),nullptr);uint64_t bits=0;memcpy(&bits,&d,sizeof(bits));put8(code,0x48);put8(code,0xB8);put64(code,bits);store(idx);vi+=3;
            } else if(vi<vals.size()&&(vals[vi].type==T_NUMBER||vals[vi].type==T_CHARLIT)&&f.type!="string"){
                put8(code,0x48);put8(code,0xB8);put64(code,(uint64_t)strtoll(vals[vi].text.c_str(),nullptr,0));store(idx);vi++;
            } else {put8(code,0x31);put8(code,0xC0);store(idx);}
        }
        if(vi<vals.size())return fail("too many values in struct initializer");return true;
    }
    bool emit_array_string(const ArrayDef&a){
        if(a.type!="string")return fail("string output requires a string array");
        if(!expect(T_LBRACKET,"'[' before array index")||!expr()||!expect(T_RBRACKET,"']' after array index"))return false;
        put8(code,0x48);put8(code,0x83);put8(code,0xE8);put8(code,1); // index is 1-based
        emit_data_base_r11();
        put8(code,0x49);put8(code,0x3B);put8(code,0x83);put32(code,(uint32_t)a.count_off);
        size_t out_of_range=jmp(0x0F,0x83);
        put8(code,0x49);put8(code,0x8B);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.items_off); // rcx = string offset
        put8(code,0x4C);put8(code,0x01);put8(code,0xD9); // rcx += data base
        put8(code,0x49);put8(code,0x8B);put8(code,0x94);put8(code,0xC3);put32(code,(uint32_t)a.lengths_off); // rdx = length
        put8(code,0xB8);put32(code,1);put8(code,0xBF);put32(code,1);put8(code,0x48);put8(code,0x89);put8(code,0xCE);syscall();
        patch_here(out_of_range);return true;
    }
    void emit_mov_reg_data_disp(uint8_t reg_code, bool extended, size_t off){
        // mov reg64, qword [r11 + disp32]
        put8(code,extended?0x4D:0x49);put8(code,0x8B);put8(code,(uint8_t)(0x83|(reg_code<<3)));put32(code,(uint32_t)off);
    }
    void emit_mov_data_disp_reg(size_t off,uint8_t reg_code,bool extended){
        // mov qword [r11 + disp32], reg64
        put8(code,extended?0x4D:0x49);put8(code,0x89);put8(code,(uint8_t)(0x83|(reg_code<<3)));put32(code,(uint32_t)off);
    }
    bool parse_array_modify(){
        p+=3; // receiver . modify
        if(!expect(T_EQUALS,"'=' after .modify")||!expect(T_LBRACE,"'{' after array modify"))return false;
        while(cur().type!=T_RBRACE&&cur().type!=T_EOF){
            if(cur().type==T_LPAREN){
                p++;if(cur().type!=T_STRING)return fail("array swap expects a string value");std::string value=cur().text;p++;
                if(!expect(T_RPAREN,"')' after swap value")||!expect(T_EQUALS,"'=' after swap value")||cur().type!=T_IDENT)return false;
                std::string arrname=cur().text;int ai=find_array(arrname);if(ai<0||arrays[ai].type!="string")return fail("array swap target must be a string array");p++;
                if(!expect(T_LBRACKET,"'[' before swap index")||cur().type!=T_NUMBER)return fail("array modify swap currently requires a literal index");
                size_t target=(size_t)strtoul(cur().text.c_str(),nullptr,10);p++;
                if(!expect(T_RBRACKET,"']' after swap index"))return false;if(cur().type==T_SEMI)p++;
                ArrayDef &a=arrays[ai];if(target<1||target>a.count)return fail("array swap index is out of range");
                auto it=std::find(a.strings.begin(),a.strings.end(),value);if(it==a.strings.end())return fail("array swap value was not found");size_t source=(size_t)(it-a.strings.begin())+1;
                if(source!=target){emit_data_base_r11();size_t to=a.items_off+(target-1)*8,from=a.items_off+(source-1)*8;
                    emit_mov_reg_data_disp(1,false,to);emit_mov_reg_data_disp(0,true,from);emit_mov_data_disp_reg(to,0,true);emit_mov_data_disp_reg(from,1,false);
                    to=a.lengths_off+(target-1)*8;from=a.lengths_off+(source-1)*8;
                    emit_mov_reg_data_disp(1,false,to);emit_mov_reg_data_disp(0,true,from);emit_mov_data_disp_reg(to,0,true);emit_mov_data_disp_reg(from,1,false);
                    std::swap(a.strings[target-1],a.strings[source-1]);
                }
                continue;
            }
            if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="add"){
                std::string arrname=cur().text;int ai=find_array(arrname);if(ai<0||arrays[ai].type!="string")return fail("array.add requires a string array");p+=3;
                if(!expect(T_LPAREN,"'(' after .add")||cur().type!=T_STRING)return fail("array.add expects a string value");std::string value=cur().text;p++;
                if(!expect(T_RPAREN,"')' after .add value")||!expect(T_EQUALS,"'=' after .add" )||cur().type!=T_IDENT||cur().text!=arrname)return fail("array.add assignment must target the same array");p++;
                if(!expect(T_LBRACKET,"'[' before array.add index")||cur().type!=T_NUMBER)return fail("array.add currently requires a literal append index");size_t target=(size_t)strtoul(cur().text.c_str(),nullptr,10);p++;
                if(!expect(T_RBRACKET,"']' after array.add index"))return false;if(cur().type==T_SEMI)p++;
                ArrayDef &a=arrays[ai];if(a.count>=a.capacity)return fail("array capacity exceeded (64 elements in this prototype)");if(target!=a.count+1)return fail("array.add index must be the next 1-based array position");
                size_t off=add_cstr(value);emit_data_base_r11();
                emit_mov_rax_data(a.count_off); // rax = count
                put8(code,0x48);put8(code,0xB9);put64(code,off); // rcx = relative string offset
                put8(code,0x49);put8(code,0x89);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.items_off);
                put8(code,0x48);put8(code,0xB9);put64(code,value.size());put8(code,0x49);put8(code,0x89);put8(code,0x8C);put8(code,0xC3);put32(code,(uint32_t)a.lengths_off);
                put8(code,0x49);put8(code,0xFF);put8(code,0x83);put32(code,(uint32_t)a.count_off);
                a.strings.push_back(value);a.count++;continue;
            }
            if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="remove"){
                std::string arrname=cur().text;int ai=find_array(arrname);if(ai<0||arrays[ai].type!="string")return fail("array.remove requires a string array");p+=3;
                if(!expect(T_LPAREN,"'(' after .remove")||cur().type!=T_STRING)return fail("array.remove expects a string value");std::string value=cur().text;p++;
                if(!expect(T_RPAREN,"')' after .remove value"))return false;if(cur().type==T_SEMI)p++;
                ArrayDef &a=arrays[ai];auto it=std::find(a.strings.begin(),a.strings.end(),value);if(it==a.strings.end())return fail("array.remove value was not found");size_t index=(size_t)(it-a.strings.begin());
                emit_data_base_r11();
                for(size_t j=index;j+1<a.count;j++){
                    emit_mov_reg_data_disp(1,false,a.items_off+(j+1)*8);emit_mov_data_disp_reg(a.items_off+j*8,1,false);
                    emit_mov_reg_data_disp(1,false,a.lengths_off+(j+1)*8);emit_mov_data_disp_reg(a.lengths_off+j*8,1,false);
                }
                put8(code,0x49);put8(code,0xFF);put8(code,0x8B);put32(code,(uint32_t)a.count_off);
                a.strings.erase(it);a.count--;continue;
            }
            return fail("unsupported array.modify operation; expected string swap, array.add, or array.remove");
        }
        if(!expect(T_RBRACE,"'}' to close array.modify"))return false;if(cur().type==T_SEMI)p++;return true;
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
        if(cur().type==T_INPUT)return fail("'input' is a keyword, not a variable; it cannot be used in expressions");
        if(cur().type==T_LBRACKET){p++;if(!expr())return false;return expect(T_RBRACKET,"']'");}
        if(cur().type==T_NUMBER || cur().type==T_CHARLIT){unsigned long v=strtoul(cur().text.c_str(),NULL,(cur().type==T_NUMBER&&cur().text.size()>2&&cur().text[0]=='0'&&(cur().text[1]=='x'||cur().text[1]=='X'))?16:10);if(v>0xffffffffUL)return fail("integer literal too large (maximum 0xFFFFFFFF)");put8(code,0xB8);put32(code,(uint32_t)v);p++;return true;}
        if(cur().type==T_AMPERSAND){ // &name: address of a variable
            p++;
            if(cur().type!=T_IDENT)return fail("expected a variable name after '&'");
            std::string n=cur().text;int i=find_var(n);
            if(i<0){std::string m="undefined variable '"+n+"' after '&'";return fail(m.c_str());}
            p++;
            if(symbols[i].caged)load(i); // a caged variable's address is its cage
            else{put8(code,0x48);put8(code,0x8D);put8(code,0x85);put32(code,(uint32_t)disp(i));} // lea rax,[rbp+disp]
            return true;
        }
        if(cur().type==T_IDENT&&(cur().text=="True"||cur().text=="False"||cur().text=="null")&&find_var(cur().text)<0){
            put8(code,0xB8);put32(code,cur().text=="True"?1:0);p++;return true;
        }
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
        if(cur().type==T_IDENT && p+1<t.size() && t[p+1].type==T_LBRACKET){
            std::string n=cur().text;int ai=find_array(n);if(ai<0)return fail("unknown array in indexed expression");
            if(arrays[ai].type=="string")return fail("string array elements are only valid in string output or string operations");
            p++;if(!expect(T_LBRACKET,"'[' before array index")||!expr()||!expect(T_RBRACKET,"']' after array index"))return false;
            put8(code,0x48);put8(code,0x83);put8(code,0xE8);put8(code,1);emit_data_base_r11();
            put8(code,0x49);put8(code,0x8B);put8(code,0x84);put8(code,0xC3);put32(code,(uint32_t)arrays[ai].items_off);return true;
        }
        if(cur().type==T_IDENT&&p+2<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT){
            std::string n=cur().text+"."+t[p+2].text;int i=resolve_var(n);if(i<0){std::string m="unknown field '"+n+"'";return fail(m.c_str());}p+=3;load(i);return true;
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

    void emit_write_string_var(int idx){
        load(idx);put8(code,0x48);put8(code,0x89);put8(code,0xC6); // rsi = pointer
        put8(code,0xBA);put32(code,(uint32_t)symbols[idx].string_len); // rdx = length
        put8(code,0xB8);put32(code,1);put8(code,0xBF);put32(code,1);syscall();
    }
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
            size_t brk=name.find('[');
            if(brk!=std::string::npos&&name.back()==']'&&find_array(name.substr(0,brk))>=0){ // {names[1]}
                int ai=find_array(name.substr(0,brk));
                LexResult sub=lex(name,file);
                if(sub.errors)return false;
                for(Token&tk:sub.tokens)tk.line=cur().line;
                std::vector<Token> saved=t;size_t saved_p=p;
                t=sub.tokens;p=0;
                bool ok=true;
                if(arrays[ai].type=="string"){p=1;ok=emit_array_string(arrays[ai]);}
                else{ok=expr();if(ok)call_print_int();}
                if(ok&&cur().type!=T_EOF)ok=fail("unexpected text inside string interpolation");
                t=saved;p=saved_p;
                if(!ok)return false;
                pos=close+1;
                continue;
            }
            int idx=resolve_var(name);
            if(name=="input"){uses_input=true;lea_data(0x48,0x35,INPUT_BUF);emit_write_cstr_rsi();}
            else if(idx>=0){
                if(symbols[idx].is_bool){
                    load(idx);put8(code,0x48);put8(code,0x85);put8(code,0xC0);
                    size_t is_false=jmp(0x0F,0x84);write_string("True");
                    size_t is_end=jmp(0xE9);patch_here(is_false);write_string("False");patch_here(is_end);
                }
                else if(symbols[idx].string_value&&symbols[idx].dyn_string){load(idx);put8(code,0x48);put8(code,0x89);put8(code,0xC6);emit_write_cstr_rsi();}
                else if(symbols[idx].string_value)emit_write_string_var(idx);
                else {if(symbols[idx].caged) load_cell_deref(idx);else load(idx);call_print_int();}
            } else {
                std::string em;
                if(find_enum_member(name,em)){write_string(em);pos=close+1;continue;}   // {Member} prints the enum member's text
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

    // ---- do;/enddo; blocks, input/scanln/afterchar, string compare, os.*.relpath ----
    void emit_write_cstr_rsi(){ // write the NUL-terminated string at rsi to stdout
        put8(code,0x48);put8(code,0x89);put8(code,0xF2);                       // mov rdx,rsi
        put8(code,0x80);put8(code,0x3A);put8(code,0x00);                       // L: cmp byte [rdx],0
        put8(code,0x74);put8(code,0x05);                                       // je E
        put8(code,0x48);put8(code,0xFF);put8(code,0xC2);                       // inc rdx
        put8(code,0xEB);put8(code,0xF6);                                       // jmp L
        put8(code,0x48);put8(code,0x29);put8(code,0xF2);                       // E: sub rdx,rsi
        put8(code,0xB8);put32(code,1);put8(code,0xBF);put32(code,1);syscall();
    }
    void emit_write_cstr_rsi_fd(){ // write the NUL-terminated string at rsi to the fd in rdi
        const uint8_t c[]={0x48,0x89,0xF2,0x80,0x3A,0x00,0x74,0x05,0x48,0xFF,0xC2,0xEB,0xF6,0x48,0x29,0xF2,0xB8,0x01,0x00,0x00,0x00,0x0F,0x05};
        code.insert(code.end(),c,c+sizeof(c));
    }
    int ensure_global_var(const char*n){
        int i=find_var(n);if(i>=0)return i;
        i=declare_var(n,false,true);if(i<0)return -1;
        put8(code,0x31);put8(code,0xC0);store(i);return i;
    }
    int ensure_afterchar(){
        size_t before=symbols.size();int i=ensure_global_var("afterchar");
        if(i>=0&&symbols.size()>before){symbols[i].string_value=true;symbols[i].dyn_string=true;}
        return i;
    }
    bool accept_do(){if(cur().type==T_DO){p++;if(cur().type==T_SEMI)p++;return true;}return false;}
    bool do_block(){
        while(cur().type!=T_EOF&&cur().type!=T_ENDDO&&cur().type!=T_ELIF&&cur().type!=T_ELSE){
            size_t old=p;if(!statement())return false;
            if(p==old)return fail("compiler made no progress in do block");
        }
        return true;
    }
    // IDENT [ expr ] on a string array. Leaves rax = 0-based index, r11 = data base; out-of-range jumps go to fails.
    bool parse_str_elem_ref(int &ai,std::vector<size_t>&fails){
        std::string name=cur().text;ai=find_array(name);
        if(ai<0||arrays[ai].type!="string"){std::string m="'"+name+"' is not a string array";return fail(m.c_str());}
        p++;
        if(cur().type==T_LBRACKET){p++;if(!expr()||!expect(T_RBRACKET,"']' after array index"))return false;}
        else{put8(code,0xB8);put32(code,1);}
        put8(code,0x48);put8(code,0x83);put8(code,0xE8);put8(code,1);          // sub rax,1
        emit_data_base_r11();
        put8(code,0x49);put8(code,0x3B);put8(code,0x83);put32(code,(uint32_t)arrays[ai].count_off); // cmp rax,[r11+count]
        fails.push_back(jmp(0x0F,0x83));                                        // jae -> no match
        return true;
    }
    // r14 = runtime string, compare for equality with literal (r14 advances; then must sit on NUL)
    void emit_streq_tail(const std::string&lit,std::vector<size_t>&fails){
        lea_data(0x48,0x35,add_cstr(lit));call_to(ml_calls);
        put8(code,0x48);put8(code,0x85);put8(code,0xC0);fails.push_back(jmp(0x0F,0x84));
        put8(code,0x41);put8(code,0x80);put8(code,0x3E);put8(code,0x00);fails.push_back(jmp(0x0F,0x85));
    }
    bool parse_input_condition(std::vector<size_t>&fails){
        p++; // input
        if(cur().type!=T_EQUALS&&cur().type!=T_EQEQ)return fail("'input' can only be compared with '='; it is a keyword, not a variable");
        p++;
        if(cur().type==T_LPAREN&&p+2<t.size()&&t[p+1].type==T_STRING&&t[p+2].type==T_RPAREN){ // original pattern form: reads a line and matches it
            std::string pat=t[p+1].text;p+=3;emit_read_input();
            if(!compile_input_match(pat,fails))return false;
            if(cur().type==T_SEMI)p++;return true;
        }
        if(cur().type==T_STRING){ // whole-line equality
            std::string lit=cur().text;p++;uses_input=true;
            lea_data(0x4C,0x35,INPUT_BUF);emit_streq_tail(lit,fails);
            if(cur().type==T_SEMI)p++;return true;
        }
        if(cur().type==T_IDENT&&p+1<t.size()&&t[p+1].type==T_LBRACKET){ // prefix match against an array element; sets afterchar
            int ac=ensure_afterchar();if(ac<0)return false;
            int ai;if(!parse_str_elem_ref(ai,fails))return false;
            put8(code,0x49);put8(code,0x8B);put8(code,0xB4);put8(code,0xC3);put32(code,(uint32_t)arrays[ai].items_off); // mov rsi,[r11+rax*8+items]
            put8(code,0x4C);put8(code,0x01);put8(code,0xDE);                                                        // add rsi,r11
            put8(code,0x80);put8(code,0x3E);put8(code,0x00);fails.push_back(jmp(0x0F,0x84)); // a null (empty) element never matches
            uses_input=true;lea_data(0x4C,0x35,INPUT_BUF);                                                          // lea r14,[input]
            call_to(ml_calls);
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);fails.push_back(jmp(0x0F,0x84));
            uses_after=true;
            lea_data(0x48,0x3D,AFTER_BUF);                                         // lea rdi,[after]
            put8(code,0x4C);put8(code,0x89);put8(code,0xF6);                       // mov rsi,r14
            const uint8_t cp[]={0x8A,0x06,0x88,0x07,0x48,0xFF,0xC6,0x48,0xFF,0xC7,0x84,0xC0,0x75,0xF2};
            code.insert(code.end(),cp,cp+sizeof(cp));                              // strcpy loop
            lea_data(0x48,0x05,AFTER_BUF);store(ac);                               // afterchar = &after
            if(cur().type==T_SEMI)p++;return true;
        }
        return fail("expected a string or a string array element after 'input ='");
    }
    bool skip_to_close_paren(){
        int depth=0;
        while(cur().type!=T_EOF){
            TokType ty=cur().type;
            if(ty==T_LPAREN||ty==T_LBRACKET)depth++;
            else if(ty==T_RBRACKET)depth--;
            else if(ty==T_RPAREN){if(depth==0)break;depth--;}
            p++;
        }
        return true;
    }
    bool parse_tuple_condition(std::vector<size_t>&fails){
        p++; // (
        std::string name=cur().text;int vi=find_var(name);
        if(vi<0){std::string m="undefined variable '"+name+"' in condition";return fail(m.c_str());}
        p++;skip_to_close_paren();
        if(!expect(T_RPAREN,"')' after (variable, command) pair"))return false;
        if(cur().type==T_STORE){
            p++;
            if(cur().type!=T_IDENT)return fail("expected a string array name after 'store'");
            std::string an=cur().text;int ai=find_array(an);
            if(ai<0||arrays[ai].type!="string"){std::string m="'"+an+"' is not a string array";return fail(m.c_str());}
            p++;
            load(vi);put8(code,0x48);put8(code,0x89);put8(code,0xC6);              // rsi = text
            emit_data_base_r11();
            put8(code,0x49);put8(code,0x8D);put8(code,0xBB);put32(code,(uint32_t)arrays[ai].items_off); // lea rdi,[r11+items]
            emit_mov_rcx_data(arrays[ai].count_off);                               // rcx = count
            call_to(cany_calls);
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);fails.push_back(jmp(0x0F,0x84));
            if(cur().type==T_SEMI)p++;return true;
        }
        TokType op=cur().type;
        if(!comparison_operator(op))return fail("expected 'store' or a comparison after (variable, command)");
        p++;
        int ri=ensure_global_var("$osresult");if(ri<0)return false;
        load(ri);push();if(!expr())return false;mov_rcx_rax();pop();
        put8(code,0x48);put8(code,0x39);put8(code,0xC8);
        if(cur().type==T_SEMI)p++;
        fails.push_back(emit_false_jump(op));return true;
    }
    bool scanln_statement(){
        p++;if(!expect(T_LPAREN,"'(' after scanln"))return false;
        if(cur().type==T_STRING){write_string(cur().text);p++;}
        else if(cur().type==T_IDENT){int ai=find_array(cur().text);if(ai<0||arrays[ai].type!="string")return fail("scanln expects a string array or a prompt string");p++;}
        else return fail("scanln expects a string array or a prompt string");
        if(!expect(T_RPAREN,"')' after scanln"))return false;
        if(cur().type==T_SEMI)p++;
        emit_read_input();return true;
    }
    bool for_statement(){
        p++; // for
        std::string name=cur().text;int vi=find_var(name);
        if(vi>=0){
            p++;
            if(cur().type==T_LBRACKET){p++;if(cur().type!=T_NUMBER||cur().text!="1")return fail("a single value only has element [1]");p++;if(!expect(T_RBRACKET,"']'"))return false;}
            if(symbols[vi].caged)load_cell_deref(vi);else load(vi);
        } else {
            int ai=find_array(name);
            if(ai<0||arrays[ai].type=="string"){std::string m="for expects a numeric variable or array, got '"+name+"'";return fail(m.c_str());}
            if(!expr())return false;
        }
        int c=declare_var("$for"+std::to_string(cap_counter++),false);if(c<0)return false;
        store(c);
        size_t head=code.size();
        load(c);put8(code,0x48);put8(code,0x85);put8(code,0xC0);
        size_t exit_j=jmp(0x0F,0x8E); // jle -> done
        if(!accept_do())return fail("expected 'do;' after for header");
        while(cur().type!=T_ENDDO){
            if(cur().type==T_EOF)return fail("expected 'enddo' to close for loop");
            size_t old=p;if(!statement())return false;
            if(p==old)return fail("compiler made no progress in for body");
        }
        p++;if(cur().type==T_SEMI)p++;
        load(c);put8(code,0x48);put8(code,0xFF);put8(code,0xC8);store(c);        // counter--
        size_t back=jmp(0xE9);patch_to(back,head);
        patch_here(exit_j);return true;
    }
    bool parse_block_function(const std::string&key){
        if(!expect(T_EQUALS,"'=' before function body")||!expect(T_LBRACE,"'{' to begin function body"))return false;
        const bool auto_run=(ns_block_level>=0&&block_depth==ns_block_level&&!key.empty()&&key[0]!='\x01');
        size_t skip=jmp(0xE9);named_functions[key]=code.size();block_depth++;
        while(cur().type!=T_RBRACE){
            if(cur().type==T_EOF)return fail("missing '}' to close function body");
            size_t old=p;if(!statement())return false;
            if(p==old)return fail("compiler made no progress in function body");
        }
        p++;if(cur().type==T_SEMI)p++;
        block_depth--;put8(code,0x31);put8(code,0xC0);put8(code,0xC3);patch_here(skip);
        if(auto_run){put8(code,0xE8);named_calls.push_back({code.size(),key});put32(code,0);} // invoking the Namespace wakes this func
        return true;
    }
    bool os_relpath_statement(const std::string&op){
        p+=5; // os . op . relpath
        if(!expect(T_LPAREN,"'(' after os call"))return false;
        int ri=ensure_global_var("$osresult");if(ri<0)return false;
        if(cur().type==T_STRING){lea_data(0x48,0x3D,add_cstr(cur().text));p++;}
        else if(cur().type==T_IDENT){
            std::string n=cur().text;int vi=find_var(n);
            if(vi<0){std::string m="undefined variable '"+n+"' in os call";return fail(m.c_str());}
            p++;load(vi);put8(code,0x48);put8(code,0x89);put8(code,0xC7);          // mov rdi,rax
        } else return fail("os path argument must be a string variable or string literal");
        if(cur().type==T_COMMA){
            p++;
            if(cur().type!=T_IDENT||find_array(cur().text)<0)return fail("second os argument must be a command reference such as commands[1]");
            skip_to_close_paren();
        }
        if(!expect(T_RPAREN,"')' after os call"))return false;
        if(cur().type==T_SEMI)p++;
        if(op=="appendln"){ // append the current input line to the file
            uses_input=true;
            put8(code,0xBE);put32(code,0x441);put8(code,0xBA);put32(code,0x1A4);put8(code,0xB8);put32(code,2);syscall();
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);size_t bad=jmp(0x0F,0x88);
            put8(code,0x48);put8(code,0x89);put8(code,0xC7);
            lea_data(0x48,0x35,INPUT_BUF);emit_write_cstr_rsi_fd();
            lea_data(0x48,0x35,add_cstr("\n"));put8(code,0xBA);put32(code,1);put8(code,0xB8);put32(code,1);syscall();
            put8(code,0xB8);put32(code,3);syscall();
            patch_here(bad);
        }
        else if(op=="show"){ // print the file
            put8(code,0x31);put8(code,0xF6);put8(code,0xB8);put32(code,2);syscall();
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);size_t bad=jmp(0x0F,0x88);
            const uint8_t head[]={0x48,0x89,0xC7,0x48,0x81,0xEC,0x00,0x02,0x00,0x00};
            code.insert(code.end(),head,head+sizeof(head));
            size_t loop=code.size();
            const uint8_t rd[]={0x31,0xC0,0x48,0x89,0xE6,0xBA,0x00,0x02,0x00,0x00,0x0F,0x05,0x48,0x85,0xC0};
            code.insert(code.end(),rd,rd+sizeof(rd));
            size_t done=jmp(0x0F,0x8E);
            const uint8_t wr[]={0x48,0x89,0xC2,0x57,0xBF,0x01,0x00,0x00,0x00,0xB8,0x01,0x00,0x00,0x00,0x0F,0x05,0x5F};
            code.insert(code.end(),wr,wr+sizeof(wr));
            size_t back=jmp(0xE9);patch_to(back,loop);patch_here(done);
            const uint8_t tail[]={0x48,0x81,0xC4,0x00,0x02,0x00,0x00,0xB8,0x03,0x00,0x00,0x00,0x0F,0x05};
            code.insert(code.end(),tail,tail+sizeof(tail));
            patch_here(bad);
        }
        else if(op=="mkdir"){put8(code,0xBE);put32(code,0x1ED);put8(code,0xB8);put32(code,83);syscall();}
        else if(op=="mkfile"){
            put8(code,0xBE);put32(code,0x41);put8(code,0xBA);put32(code,0x1A4);put8(code,0xB8);put32(code,2);syscall();
            put8(code,0x48);put8(code,0x85);put8(code,0xC0);size_t bad=jmp(0x0F,0x88);
            put8(code,0x48);put8(code,0x89);put8(code,0xC7);put8(code,0xB8);put32(code,3);syscall();
            patch_here(bad);
        }
        else if(op=="checkitem"){put8(code,0x31);put8(code,0xF6);put8(code,0xB8);put32(code,21);syscall();}
        else {put8(code,0xB8);put32(code,87);syscall();} // remove
        put8(code,0x48);put8(code,0x85);put8(code,0xC0);                           // test rax,rax
        put8(code,0x0F);put8(code,0x94);put8(code,0xC0);                           // sete al
        put8(code,0x48);put8(code,0x0F);put8(code,0xB6);put8(code,0xC0);           // movzx rax,al  (1 = success/exists)
        store(ri);return true;
    }

    bool parse_conditional_test(std::vector<size_t>& false_jumps) {
        if (cur().type == T_INPUT) return parse_input_condition(false_jumps);
        if (cur().type == T_LPAREN && p + 2 < t.size() && t[p + 1].type == T_IDENT && t[p + 2].type == T_COMMA)
            return parse_tuple_condition(false_jumps);
        if (cur().type == T_IDENT && p + 1 < t.size() && find_array(cur().text) >= 0 &&
            arrays[find_array(cur().text)].type == "string" &&
            (t[p + 1].type == T_EQUALS || t[p + 1].type == T_EQEQ || t[p + 1].type == T_LBRACKET)) {
            int ai; if (!parse_str_elem_ref(ai, false_jumps)) return false;
            put8(code,0x4D);put8(code,0x8B);put8(code,0xB4);put8(code,0xC3);put32(code,(uint32_t)arrays[ai].items_off); // mov r14,[r11+rax*8+items]
            put8(code,0x4D);put8(code,0x01);put8(code,0xDE);                                                        // add r14,r11
            if (cur().type != T_EQUALS && cur().type != T_EQEQ) return fail("expected '=' when comparing a string");
            p++;
            bool par = false; if (cur().type == T_LPAREN) { par = true; p++; }
            if (cur().type != T_STRING) return fail("expected a string literal to compare with");
            std::string lit = cur().text; p++;
            if (par && !expect(T_RPAREN, "')' after string")) return false;
            emit_streq_tail(lit, false_jumps);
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
        const bool do_mode = accept_do();   // `if cond do; ... enddo;` form
        if (!do_mode) skip_then();
        std::vector<size_t> end_jumps;
        while (true) {
            if (!(do_mode ? do_block() : statement_block(base_indent))) return false;

            if (cur().type == T_ELIF && (do_mode || cur().indent >= base_indent)) {
                end_jumps.push_back(jmp(0xE9));
                for (size_t j : false_jumps) patch_here(j);
                false_jumps.clear();
                p++;
                if (!parse_conditional_test(false_jumps)) return false;
                if (do_mode) accept_do(); else skip_then();
                continue;
            }

            if (cur().type == T_ELSE && (do_mode || cur().indent >= base_indent)) {
                end_jumps.push_back(jmp(0xE9));
                for (size_t j : false_jumps) patch_here(j);
                p++;
                if (!expect(T_COLON, "':' after else")) return false;
                if (!(do_mode ? do_block() : statement_block(base_indent))) return false;
            } else if (do_mode && cur().type == T_ENDDO) {
                // `enddo;` followed by elif / else: the chain continues
                size_t q = p + 1;
                if (q < t.size() && t[q].type == T_SEMI) q++;
                if (q < t.size() && t[q].type == T_ELIF) {
                    p = q + 1;
                    end_jumps.push_back(jmp(0xE9));
                    for (size_t j : false_jumps) patch_here(j);
                    false_jumps.clear();
                    if (!parse_conditional_test(false_jumps)) return false;
                    accept_do();
                    continue;
                }
                if (q < t.size() && t[q].type == T_ELSE) {
                    p = q + 1;
                    end_jumps.push_back(jmp(0xE9));
                    for (size_t j : false_jumps) patch_here(j);
                    if (!expect(T_COLON, "':' after else")) return false;
                    if (!statement_block(base_indent)) return false;
                    for (size_t j : end_jumps) patch_here(j);
                    return true;
                }
                for (size_t j : false_jumps) patch_here(j);
            } else {
                for (size_t j : false_jumps) patch_here(j);
            }

            if (do_mode) {
                if (cur().type != T_ENDDO) return fail("expected 'enddo' to close 'do;' block");
                p++; if (cur().type == T_SEMI) p++;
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
        if(cur().type==T_MODIFY&&p+1<t.size()&&t[p+1].type==T_DOT)return parse_modify_dot();
        if(cur().type==T_CAGE&&p+1<t.size()&&t[p+1].type==T_DOT)return parse_cage_remove();
        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_STAR&&t[p+2].type==T_IDENT&&t[p+2].text=="p"&&t[p+3].type==T_EQUALS)return parse_to_pointer();
        if(cur().type==T_IDENT&&p+2<t.size()&&t[p+1].type==T_LPAREN&&t[p+2].type==T_STRING){
            if(cur().text=="enum")return parse_enum_decl();
            if(cur().text=="switch")return parse_switch();
            if(cur().text=="Namespace")return parse_namespace();
        }
        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_DOT&&(t[p+2].type==T_MODIFY||(t[p+2].type==T_IDENT&&t[p+2].text=="modify")))return parse_array_modify();
        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_IDENT&&t[p+2].type==T_EQUALS&&t[p+3].type==T_LBRACE&&find_type(cur().text)>=0)return parse_class_instance();
        if(cur().type==T_IDENT&&cur().text=="struct"&&p+1<t.size()&&t[p+1].type==T_IDENT&&find_type(t[p+1].text)>=0)return parse_struct_instance();
        if(cur().type==T_IDENT&&(cur().text=="struct"||cur().text=="class"||cur().text=="subclass"))return parse_type_definition();
        if(cur().type==T_IDENT&&p+4<t.size()&&t[p+1].type==T_LPAREN&&t[p+2].type==T_IDENT&&t[p+3].type==T_RPAREN&&t[p+4].type==T_EQUALS)return parse_typed_array_decl();
        if(cur().type==T_IDENT&&p+2<t.size()&&t[p+1].type==T_EQUALS&&t[p+2].type==T_LBRACE)return parse_table_decl();
        if(skip_example())return true;
        if(cur().type==T_INPUT)return fail("'input' is a reserved keyword, not a variable; it cannot be declared or assigned");
        if(cur().type==T_ENDDO)return fail("'enddo' without a matching 'do;'");
        if(cur().type==T_SCANLN)return scanln_statement();
        if(cur().type==T_EXIT){p++;if(cur().type==T_SEMI)p++;emit_auto_cage_cleanup();exit_code(0);return true;}
        if(cur().type==T_BREAK){ // idle until Ctrl+C
            p++;if(cur().type==T_SEMI)p++;
            put8(code,0xB8);put32(code,34);syscall();put8(code,0xEB);put8(code,0xF7);   // L: pause(); jmp L
            return true;
        }
        if(cur().type==T_CSTAT){
            p++;if(!expect(T_LPAREN,"'(' after cstat")||cur().type!=T_STRING)return fail("cstat expects a quoted name");
            std::string name=cur().text;p++;
            if(!expect(T_RPAREN,"')' after cstat name"))return false;
            std::string key=std::string("\x01")+"cstat:"+name;
            if(named_functions.find(key)!=named_functions.end())return fail("cstat name is already registered");
            return parse_block_function(key);
        }
        if(cur().type==T_CONTINUE){
            p++;if(!expect(T_LPAREN,"'(' after continue"))return false;
            if(cur().type!=T_IDENT&&cur().type!=T_STRING)return fail("continue expects a cstat name");
            std::string name=cur().text;p++;
            if(!expect(T_RPAREN,"')' after cstat name"))return false;
            if(cur().type==T_SEMI)p++;
            put8(code,0xE8);named_calls.push_back({code.size(),std::string("\x01")+"cstat:"+name});put32(code,0);
            return true;
        }
        if(cur().type==T_IDENT&&cur().text=="for"&&p+1<t.size()&&t[p+1].type==T_IDENT)return for_statement();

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
                if(t[close].type!=T_IDENT&&t[close].type!=T_NUMBER){only_names=false;break;}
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
            std::string name=cur().text;p++;if(!expect(T_RPAREN,"')' after function name"))return false;
            if(named_functions.find(name)!=named_functions.end())return fail("function name is already registered");
            if(cur().type==T_EQUALS)return parse_block_function(name);
            if(!expect(T_SEMI,"';' after func declaration"))return false;
            named_functions[name]=code.size();in_named_function=true;return true;
        }
        if(cur().type==T_IF)return if_statement();
        if(cur().type==T_DURING)return during_statement();
        if(cur().type==T_ELSE)return fail("'else' without a matching 'if'");
        if(cur().type==T_ELIF)return elif_statement();
        if(cur().type==T_EXEC_PARENT){p++;return expect(T_SEMI,"';' after execparentcode");}
        if(cur().type==T_CONSTANT)return parse_constant_decl();

        // Assignment to an instance field: object.field = value;
        if(cur().type==T_IDENT&&p+3<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+3].type==T_EQUALS){
            std::string field=cur().text+"."+t[p+2].text;int idx=resolve_var(field);if(idx<0)return fail("unknown object field in assignment");p+=4;if(cur().type==T_LPAREN)p++;if(!expr())return false;if(cur().type==T_RPAREN)p++;if(cur().type==T_SEMI)p++;store(idx);return true;
        }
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

        // Untyped declaration: name = (value);  True/False make it a bool, a quoted string makes a string.
        if(cur().type==T_IDENT&&p+1<t.size()&&t[p+1].type==T_EQUALS&&find_var(cur().text)<0&&find_table(cur().text)<0&&find_array(cur().text)<0){
            std::string name=cur().text;p+=2;
            const bool paren=(cur().type==T_LPAREN);
            const size_t v=paren?p+1:p;
            const TokType after=(v+1<t.size())?t[v+1].type:T_EOF;
            if(v<t.size()&&t[v].type==T_STRING&&(paren?after==T_RPAREN:true)){
                std::string value=t[v].text;p=paren?v+2:v+1;if(cur().type==T_SEMI)p++;
                int idx=declare_var(name,false);if(idx<0)return false;
                size_t off=add_cstr(value);lea_data(0x48,0x05,off);store(idx);
                symbols[idx].string_value=true;symbols[idx].string_len=value.size();return true;
            }
            bool is_bool=v<t.size()&&t[v].type==T_IDENT&&(t[v].text=="True"||t[v].text=="False")&&find_var(t[v].text)<0&&
                (paren?after==T_RPAREN:!(after==T_PLUS||after==T_MINUS||after==T_STAR||after==T_SLASH||after==T_AMPERSAND||after==T_PIPE||after==T_CARET||after==T_SHL||after==T_SHR));
            if(!expr())return false;
            if(is_bool)emit_normalize_bool();
            if(cur().type==T_SEMI)p++;
            int idx=declare_var(name,false);if(idx<0)return false;
            symbols[idx].is_bool=is_bool;store(idx);return true;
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
            if(cur().type==T_STRING){std::string s=cur().text;p++;if(!expect(T_RPAREN,"')' after printf"))return false;if(cur().type==T_SEMI)p++;return print_interpolated(s);}
            if(cur().type==T_LBRACE){
                p++;
                if(cur().type==T_IDENT&&p+2<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT){std::string field=cur().text+"."+t[p+2].text;int fi=find_var(field);if(fi>=0&&symbols[fi].string_value){p+=3;emit_write_string_var(fi);}else{if(!expr())return false;call_print_int();}}
                else if(cur().type==T_IDENT&&p+1<t.size()&&t[p+1].type==T_LBRACKET){std::string an=cur().text;int ai=find_array(an);if(ai<0)return fail("unknown array in printf expression");if(arrays[ai].type=="string"){p++;if(!emit_array_string(arrays[ai]))return false;}else{if(!expr())return false;call_print_int();}}
                else {if(!expr())return false;call_print_int();}
                if(!expect(T_RBRACE,"'}' after printf expression"))return false;
                bool newline=false;if(cur().type==T_SLASH&&p+1<t.size()&&t[p+1].type==T_IDENT&&t[p+1].text=="n"){p+=2;newline=true;}
                if(!expect(T_RPAREN,"')' after printf expression"))return false;if(cur().type==T_SEMI)p++;
                if(newline)write_string("\n");return true;
            }
            return fail("printf expects a string literal or braced expression");
        }

        if(cur().type==T_IDENT&&cur().text=="os"&&p+2<t.size()&&
           t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&t[p+2].text=="changedir")
            return os_changedir_statement();
        if(cur().type==T_IDENT&&cur().text=="os"&&p+4<t.size()&&t[p+1].type==T_DOT&&t[p+2].type==T_IDENT&&
           (t[p+2].text=="show"||t[p+2].text=="appendln"||t[p+2].text=="mkdir"||t[p+2].text=="mkfile"||t[p+2].text=="checkitem"||t[p+2].text=="remove")&&
           t[p+3].type==T_DOT&&t[p+4].type==T_IDENT&&t[p+4].text=="relpath")
            return os_relpath_statement(t[p+2].text);

        if(cur().type==T_IDENT&&cur().text=="skim")
            return skim_statement();

        if(cur().type==T_RETURN){
            p++;
            bool called=false;
            if(cur().type==T_LBRACE){ // return {Function Name}: run the function, then return its result
                size_t close=p+1;bool only_names=true;std::string fname;
                while(close<t.size()&&t[close].type!=T_RBRACE){
                    if(t[close].type!=T_IDENT&&t[close].type!=T_NUMBER){only_names=false;break;}
                    if(!fname.empty())fname+=' ';fname+=t[close].text;close++;
                }
                const bool single_var=(close==p+2&&find_var(t[p+1].text)>=0); // return {x}; of a variable keeps its old meaning
                if(only_names&&close<t.size()&&t[close].type==T_RBRACE&&!fname.empty()&&!single_var){
                    p=close+1;
                    put8(code,0xE8);named_calls.push_back({code.size(),fname});put32(code,0);
                    called=true;
                }
            }
            if(called){}
            else if(cur().type==T_LBRACE){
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

            if(in_named_function||block_depth>0){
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
            const bool bare=(i<all.size()&&all[i].type==T_EQUALS); // `int main = { ... }` is the primary int
            if(!bare){if(i>=all.size()||all[i].type!=T_LPAREN)return fail("expected '(' after int name");i++;}
            DeclRole role=ROLE_PRIMARY;
            if(!bare&&i<all.size()&&(all[i].type==T_IDENT||all[i].type==T_UNCLASSIFIED)){std::string r=all[i++].text;if(r=="child")role=ROLE_CHILD;else if(r=="subint")role=ROLE_SUBINT;else if(r=="subchild")role=ROLE_SUBCHILD;else if(r=="unclassified")role=ROLE_UNCLASSIFIED;else return fail("unknown int declaration role");}
            if(!bare){if(i>=all.size()||all[i].type!=T_RPAREN)return fail("expected ')' after int declaration role");i++;}
            if(i>=all.size()||all[i].type!=T_EQUALS)return fail("expected '=' after int declaration");i++;
            if(i>=all.size()||all[i].type!=T_LBRACE)return fail("expected '{' to begin int body");size_t open=i++;int depth=1;
            while(i<all.size()&&depth){if(all[i].type==T_LBRACE)depth++;else if(all[i].type==T_RBRACE)depth--;i++;}
            if(depth)return fail("missing '}' in int declaration");size_t close=i-1;
            Declaration d;d.name=name;d.role=role;d.body=body_tokens(all,open,close);d.scope=-1;d.line=line;decls.push_back(d);
            if(role==ROLE_PRIMARY){if(primary>=0)return fail("only one primary int with empty parentheses is allowed");primary=(int)decls.size()-1;}
        }
        if(primary<0)return fail("missing primary int declaration such as 'int main() = { ... }'");
        const std::string primary_name=decls[primary].name;
        {int tdepth=0,pdepth=0;for(size_t k=0;k<all.size();k++){
            if(tdepth==0&&k+2<all.size()&&all[k].type==T_IDENT&&all[k+1].type==T_EQUALS&&all[k+2].type==T_LBRACE){tdepth=1;k+=2;continue;}
            if(tdepth>0){if(all[k].type==T_LBRACE)tdepth++;else if(all[k].type==T_RBRACE)tdepth--;continue;}
            if(all[k].type==T_LPAREN||all[k].type==T_LBRACKET)pdepth++;else if(all[k].type==T_RPAREN||all[k].type==T_RBRACKET)pdepth--;
            if(pdepth==0&&all[k].type==T_COMMA){sequence_mode=true;break;}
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
        for(size_t k=0;k+1<decls[primary].body.size();k++)if(decls[primary].body[k].type==T_FUNC&&k+4<decls[primary].body.size()&&decls[primary].body[k+1].type==T_LPAREN&&decls[primary].body[k+2].type==T_STRING&&decls[primary].body[k+3].type==T_RPAREN&&decls[primary].body[k+4].type==T_SEMI){primary_has_named_func=true;break;}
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
        emit_helper(cany_code,sizeof(cany_code),cany_calls);
        for(const NamedCallPatch &cp:named_calls){auto it=named_functions.find(cp.name);if(it==named_functions.end()){std::string nm=cp.name;bool cs=!nm.empty()&&nm[0]=='\x01';if(cs)nm=nm.substr(7);std::string m=std::string(cs?"continue() to undefined cstat '":"call to unregistered function '")+nm+"'";return fail(m.c_str());}int32_t rel=(int32_t)(it->second-(cp.at+4));for(int k=0;k<4;k++)code[cp.at+k]=(uint8_t)((uint32_t)rel>>(8*k));}
        uint32_t frame=(uint32_t)(((symbols.size()*8+15)/16)*16);for(int k=0;k<4;k++)code[frame_patch+k]=(uint8_t)(frame>>(8*k));
        return true;
    }

    Bytes build_elf(){
        size_t input_off=0;
        size_t after_off=0;
        if(uses_input){input_off=data.size();data.resize(data.size()+INPUT_MAX,0);}
        if(uses_after){after_off=data.size();data.resize(data.size()+INPUT_MAX,0);}
        uint64_t code_addr=BASE+HDR,data_addr=code_addr+code.size();
        for(const Patch&pt:patches){
            size_t data_off=pt.data_off==INPUT_BUF?input_off:pt.data_off==AFTER_BUF?after_off:pt.data_off;
            int32_t d=(int32_t)((data_addr+data_off)-(code_addr+pt.at+4));
            for(int i=0;i<4;i++)code[pt.at+i]=(uint8_t)((uint32_t)d>>(8*i));
        }
        uint64_t total=HDR+code.size()+data.size();
        Bytes e;const uint8_t ident[16]={0x7F,'E','L','F',2,1,1,0,0,0,0,0,0,0,0,0};
        e.insert(e.end(),ident,ident+16);put16(e,2);put16(e,0x3E);put32(e,1);put64(e,code_addr);put64(e,64);put64(e,0);put32(e,0);put16(e,64);put16(e,56);put16(e,1);put16(e,64);put16(e,0);put16(e,0);put32(e,1);put32(e,7);put64(e,0);put64(e,BASE);put64(e,BASE);put64(e,total);put64(e,total);put64(e,0x1000);e.insert(e.end(),code.begin(),code.end());e.insert(e.end(),data.begin(),data.end());return e;
    }
};


// `introduce "module.2b"` imports named func(...) definitions from another
// BYTEIX-BASIC source file. Quoted paths are relative to the importing file;
// angle-bracket paths are used as supplied (absolute/user paths).
static std::string source_directory(const std::string &path) {
    size_t slash = path.find_last_of("/\\");
    return slash == std::string::npos ? std::string(".") : path.substr(0, slash);
}

static bool extract_named_functions(const std::string &src, std::string &out) {
    size_t pos = 0;
    bool found = false;
    while ((pos = src.find("func", pos)) != std::string::npos) {
        if (pos > 0 && (isalnum((unsigned char)src[pos-1]) || src[pos-1]=='_')) { pos += 4; continue; }
        size_t q = pos + 4;
        while (q < src.size() && isspace((unsigned char)src[q])) q++;
        if (q >= src.size() || src[q] != '(') { pos += 4; continue; }
        size_t eq = src.find('=', q + 1);
        if (eq == std::string::npos) break;
        size_t open = src.find('{', eq + 1);
        if (open == std::string::npos) break;
        int depth = 1; bool in_string = false; bool escaped = false;
        size_t i = open + 1;
        for (; i < src.size() && depth; ++i) {
            char c = src[i];
            if (in_string) {
                if (escaped) escaped = false;
                else if (c == '\\') escaped = true;
                else if (c == '"') in_string = false;
                continue;
            }
            if (c == '"') { in_string = true; continue; }
            if (c == '~' && i + 1 < src.size() && src[i+1] == '!') {
                while (i < src.size() && src[i] != '\n') i++;
                continue;
            }
            if (c == '{') depth++;
            else if (c == '}') depth--;
        }
        if (depth != 0) return false;
        size_t end = i;
        if (end < src.size() && src[end] == ';') end++;
        out.append(src, pos, end - pos);
        out += "\n";
        found = true;
        pos = end;
    }
    return found;
}

static bool expand_introduces(std::string &src, const char *source_path) {
    std::string imported;
    const std::string base = source_directory(source_path);
    std::string cleaned;
    size_t line_start = 0;
    while (line_start < src.size()) {
        size_t line_end = src.find('\n', line_start);
        if (line_end == std::string::npos) line_end = src.size();
        std::string line = src.substr(line_start, line_end - line_start);
        size_t first = line.find_first_not_of(" \t\r");
        bool directive = false;
        if (first != std::string::npos && line.compare(first, 9, "introduce") == 0 &&
            (first + 9 == line.size() || isspace((unsigned char)line[first+9]))) {
            size_t a = line.find_first_not_of(" \t", first + 9);
            if (a != std::string::npos && (line[a] == '"' || line[a] == '<')) {
                char close = line[a] == '"' ? '"' : '>';
                size_t b = line.find(close, a + 1);
                if (b == std::string::npos) {
                    fprintf(stderr, "%s: error: unterminated introduce path\n", source_path);
                    return false;
                }
                std::string path = line.substr(a + 1, b - a - 1);
                if (line[a] == '"' && !path.empty() && path[0] != '/') path = base + "/" + path;
                std::string module;
                if (!read_file(path.c_str(), module)) {
                    fprintf(stderr, "%s: error: cannot introduce '%s'\n", source_path, path.c_str());
                    return false;
                }
                std::string definitions;
                if (!extract_named_functions(module, definitions)) {
                    fprintf(stderr, "%s: error: '%s' contains no named func(...) definitions\n", source_path, path.c_str());
                    return false;
                }
                imported += definitions;
                directive = true;
            }
        }
        if (!directive) {
            cleaned += line;
            if (line_end < src.size()) cleaned += '\n';
        }
        line_start = line_end + (line_end < src.size() ? 1 : 0);
    }
    if (!imported.empty()) {
        size_t main_pos = cleaned.find("int main");
        size_t open = main_pos == std::string::npos ? std::string::npos : cleaned.find('{', main_pos);
        if (open == std::string::npos) {
            fprintf(stderr, "%s: error: introduce requires a primary int main body\n", source_path);
            return false;
        }
        cleaned.insert(open + 1, "\n" + imported);
    }
    src.swap(cleaned);
    return true;
}

int main(int argc,char**argv){if(argc==2){fprintf(stderr,"2BC: quote the output separator: ./2BC source.2b '>>' output\n");return 1;}if(argc!=4||strcmp(argv[2],">>")){fprintf(stderr,"usage: ./2BC <source.2b> '>>' <output>\n");return 1;}const char*src_path=argv[1],*out_path=argv[3];size_t len=strlen(src_path);if(len<3||strcmp(src_path+len-3,".2b")){fprintf(stderr,"2BC: source file must have a .2b extension\n");return 1;}std::string src;if(!read_file(src_path,src)){fprintf(stderr,"2BC: cannot open '%s'\n",src_path);return 1;}if(!expand_introduces(src,src_path))return 1;LexResult lr=lex(src,src_path);if(lr.errors){fprintf(stderr,"%d error(s); not compiling.\n",lr.errors);return 1;}Compiler c(lr.tokens,src_path);if(!c.program())return 1;Bytes elf=c.build_elf();FILE*f=fopen(out_path,"wb");if(!f){fprintf(stderr,"2BC: cannot write '%s'\n",out_path);return 1;}size_t wrote=fwrite(elf.data(),1,elf.size(),f);fclose(f);if(wrote!=elf.size()){fprintf(stderr,"2BC: write failed\n");return 1;}chmod(out_path,0755);printf("2BC: %s -> %s (%zu bytes)\n",src_path,out_path,elf.size());return 0;}
