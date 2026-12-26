#include <stdio.h>
#include <string.h>
#include <string>
#include <vector>

// Token Types
enum TokType {
    T_INT, T_CONSTANT, T_RETURN, T_IF, T_ELSE, T_ELIF, T_FUNC, T_DURING, T_EXEC_PARENT,
    T_MANIFEST, T_ASSIGN, T_CAGE, T_SUBCAGE, T_MODIFY, T_MOVE, T_RELEASE, T_RAW_ADDR,
    T_UNCLASSIFIED, T_GLOBAL,
    T_DO, T_ENDDO, T_STORE, T_SCANLN, T_EXIT, T_BREAK, T_CSTAT, T_CONTINUE, T_INPUT,
    T_IDENT, T_NUMBER, T_CELL_SIZE, T_STRING, T_CHARLIT,
    T_LPAREN, T_RPAREN, T_LBRACE, T_RBRACE, T_LBRACKET, T_RBRACKET,
    T_EQUALS, T_EQEQ, T_NE, T_GREATER, T_LESS, T_GE, T_LE,
    T_SEMI, T_COLON, T_COMMA, T_DOT, T_PLUS, T_PLUS_EQ, T_MINUS, T_STAR, T_SLASH,
    T_AND, T_OR, T_NOT, T_AMPERSAND, T_PIPE, T_CARET, T_TILDE, T_SHL, T_SHR,
    T_EOF
};

struct Token { TokType type; std::string text; int line; int indent; };
struct LexResult { std::vector<Token> tokens; int errors; };

// Tokens
static const char *tok_name(TokType t) {
    switch (t) {
        case T_INT: return "INT"; case T_CONSTANT: return "CONSTANT";
        case T_RETURN: return "RETURN"; case T_IF: return "IF";
        case T_MANIFEST: return "MANIFEST"; case T_ASSIGN: return "ASSIGN";
        case T_CAGE: return "CAGE"; case T_SUBCAGE: return "SUBCAGE";
        case T_MODIFY: return "MODIFY"; case T_MOVE: return "MOVE";
        case T_RELEASE: return "RELEASE"; case T_RAW_ADDR: return "RAW_ADDR";
        case T_UNCLASSIFIED: return "UNCLASSIFIED"; case T_GLOBAL: return "GLOBAL";
        case T_ELSE: return "ELSE"; case T_ELIF: return "ELIF"; case T_FUNC: return "FUNC";
        case T_DURING: return "DURING"; case T_EXEC_PARENT: return "EXEC_PARENT";
        case T_IDENT: return "IDENT"; case T_NUMBER: return "NUMBER";
        case T_CELL_SIZE: return "CELL_SIZE";
        case T_STRING: return "STRING"; case T_CHARLIT: return "CHARLIT"; case T_LPAREN: return "LPAREN";
        case T_RPAREN: return "RPAREN"; case T_LBRACE: return "LBRACE";
        case T_RBRACE: return "RBRACE"; case T_LBRACKET: return "LBRACKET"; case T_RBRACKET: return "RBRACKET"; case T_EQUALS: return "EQUALS";
        case T_EQEQ: return "EQEQ"; case T_NE: return "NOT_EQUAL";
        case T_GREATER: return "GREATER"; case T_LESS: return "LESS";
        case T_GE: return "GREATER_EQUAL"; case T_LE: return "LESS_EQUAL";
        case T_SEMI: return "SEMI"; case T_COLON: return "COLON"; case T_COMMA: return "COMMA";
        case T_DOT: return "DOT";
        case T_PLUS: return "PLUS"; case T_PLUS_EQ: return "PLUS_EQUAL"; case T_MINUS: return "MINUS";
        case T_STAR: return "STAR"; case T_SLASH: return "SLASH";
        case T_AND: return "LOGICAL_AND"; case T_OR: return "LOGICAL_OR"; case T_NOT: return "NOT";
        case T_AMPERSAND: return "AMPERSAND"; case T_PIPE: return "PIPE"; case T_CARET: return "CARET";
        case T_TILDE: return "TILDE"; case T_SHL: return "SHL"; case T_SHR: return "SHR";
        case T_DO: return "DO"; case T_ENDDO: return "ENDDO"; case T_STORE: return "STORE";
        case T_SCANLN: return "SCANLN"; case T_EXIT: return "EXIT"; case T_BREAK: return "BREAK";
        case T_CSTAT: return "CSTAT"; case T_CONTINUE: return "CONTINUE"; case T_INPUT: return "INPUT";
        case T_EOF: return "EOF";
    }
    return "?";
}

static bool is_ident_start(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
static bool is_digit(char c) { return c >= '0' && c <= '9'; }
static void lex_error(const char *file, int line, const char *msg, const char *detail) {
    fprintf(stderr, "%s:%d: error: %s%s\n", file, line, msg, detail);
}

LexResult lex(const std::string &src, const char *file) {
    LexResult r; r.errors = 0;
    size_t i = 0, n = src.size(); int line = 1, indent = 0;
    bool line_start = true;
    while (i < n) {
        if (line_start) {
            indent = 0;
            while (i < n && (src[i] == ' ' || src[i] == '\t' || src[i] == '\r')) {
                if (src[i] == ' ') indent++;
                else if (src[i] == '\t') indent += 4;
                i++;
            }
            if (i >= n) break;
            if (src[i] == '\n') { line++; i++; continue; }
            line_start = false;
        }
        char c = src[i];
        if (c == '\n') { line++; i++; line_start = true; continue; }
        if (c == ' ' || c == '\t' || c == '\r') { i++; continue; }
        if (c == '~' && i + 1 < n && src[i + 1] == '!') {
            while (i < n && src[i] != '\n') i++;
            continue;
        }
        if (is_ident_start(c)) {
            size_t s = i;
            while (i < n && (is_ident_start(src[i]) || is_digit(src[i]))) i++;
            std::string w = src.substr(s, i - s); TokType t = T_IDENT;
            if (w == "int") t = T_INT;
            else if (w == "constant") t = T_CONSTANT;
            else if (w == "return") t = T_RETURN;
            else if (w == "if") t = T_IF;
            else if (w == "else") t = T_ELSE;
            else if (w == "elif") t = T_ELIF;
            else if (w == "func") t = T_FUNC;
            else if (w == "during") t = T_DURING;
            else if (w == "execparentcode") t = T_EXEC_PARENT;
            else if (w == "manifest") t = T_MANIFEST;
            else if (w == "assign") t = T_ASSIGN;
            else if (w == "cage") t = T_CAGE;
            else if (w == "subcage") t = T_SUBCAGE;
            else if (w == "modify") t = T_MODIFY;
            else if (w == "move") t = T_MOVE;
            else if (w == "release") t = T_RELEASE;
            else if (w == "raw_addr") t = T_RAW_ADDR;
            else if (w == "unclassified") t = T_UNCLASSIFIED;
            else if (w == "global") t = T_GLOBAL;
            else if (w == "do") t = T_DO;
            else if (w == "enddo") t = T_ENDDO;
            else if (w == "store") t = T_STORE;
            else if (w == "scanln") t = T_SCANLN;
            else if (w == "exit") t = T_EXIT;
            else if (w == "break") t = T_BREAK;
            else if (w == "cstat") t = T_CSTAT;
            else if (w == "continue") t = T_CONTINUE;
            else if (w == "input") t = T_INPUT;
            r.tokens.push_back({t, w, line, indent}); continue;
        }
        if (c == '\'') {
            int start_line = line; i++;
            if (i >= n || src[i] == '\n' || src[i] == '\'') {
                lex_error(file, start_line, "empty or unterminated character literal", ""); r.errors++; continue;
            }
            unsigned char value = (unsigned char)src[i++];
            if (value == '\\' && i < n) {
                char escaped = src[i++];
                if (escaped == 'n') value = '\n';
                else if (escaped == 't') value = '\t';
                else if (escaped == '0') value = 0;
                else value = (unsigned char)escaped;
            }
            if (i >= n || src[i] != '\'') {
                lex_error(file, start_line, "character literal must contain exactly one character", ""); r.errors++;
                while (i < n && src[i] != '\'' && src[i] != '\n') i++;
                if (i < n && src[i] == '\'') i++;
                continue;
            }
            i++;
            r.tokens.push_back({T_CHARLIT, std::to_string((unsigned int)value), start_line, indent}); continue;
        }
        if (is_digit(c)) {
            size_t s = i;
            if (c == '0' && i + 1 < n && (src[i + 1] == 'x' || src[i + 1] == 'X')) {
                i += 2; while (i < n && ((src[i] >= '0' && src[i] <= '9') || (src[i] >= 'a' && src[i] <= 'f') || (src[i] >= 'A' && src[i] <= 'F'))) i++;
                r.tokens.push_back({T_NUMBER, src.substr(s, i - s), line, indent}); continue;
            }
            while (i < n && is_digit(src[i])) i++;
            std::string num = src.substr(s, i - s);
            if (i + 1 < n && src[i] == 'b' && src[i + 1] == 'c' &&
                (i + 2 >= n || (!is_ident_start(src[i + 2]) && !is_digit(src[i + 2])))) {
                i += 2;
                r.tokens.push_back({T_CELL_SIZE, num, line, indent});
            } else {
                r.tokens.push_back({T_NUMBER, num, line, indent});
            }
            continue;
        }
        if (c == '"') {
            int start_line = line; std::string val; i++; bool closed = false;
            while (i < n) {
                if (src[i] == '"') { closed = true; i++; break; }
                if (src[i] == '\n') break;
                if (src[i] == '/' && i + 1 < n && src[i + 1] == 'n') { val += '\n'; i += 2; continue; }
                val += src[i++];
            }
            if (!closed) { lex_error(file, start_line, "unterminated string literal", ""); r.errors++; }
            else r.tokens.push_back({T_STRING, val, start_line, indent});
            continue;
        }
        TokType t; size_t advance = 1; std::string spelling(1, c);
        if (i + 1 < n) {
            std::string two = src.substr(i, 2);
            if (two == "==") { t = T_EQEQ; advance = 2; spelling = two; }
            else if (two == "!=") { t = T_NE; advance = 2; spelling = two; }
            else if (two == ">=") { t = T_GE; advance = 2; spelling = two; }
            else if (two == "<=") { t = T_LE; advance = 2; spelling = two; }
            else if (two == "+=") { t = T_PLUS_EQ; advance = 2; spelling = two; }
            else if (two == "&&") { t = T_AND; advance = 2; spelling = two; }
            else if (two == "||") { t = T_OR; advance = 2; spelling = two; }
            else if (two == "<<") { t = T_SHL; advance = 2; spelling = two; }
            else if (two == ">>") { t = T_SHR; advance = 2; spelling = two; }
            else t = T_EOF;
        } else t = T_EOF;
        if (t == T_EOF) {
            switch (c) {
                case '(': t = T_LPAREN; break; case ')': t = T_RPAREN; break;
                case '{': t = T_LBRACE; break; case '}': t = T_RBRACE; break;
                case '[': t = T_LBRACKET; break; case ']': t = T_RBRACKET; break;
                case '=': t = T_EQUALS; break; case '>': t = T_GREATER; break;
                case '<': t = T_LESS; break; case ';': t = T_SEMI; break;
                case ':': t = T_COLON; break; case ',': t = T_COMMA; break; case '.': t = T_DOT; break;
                case '+': t = T_PLUS; break;
                case '-': t = T_MINUS; break; case '*': t = T_STAR; break;
                case '/': t = T_SLASH; break; case '!': t = T_NOT; break;
                case '&': t = T_AMPERSAND; break; case '|': t = T_PIPE; break;
                case '^': t = T_CARET; break; case '~': t = T_TILDE; break;
                default: { char d[8] = {'\'', c, '\'', 0}; lex_error(file, line, "unexpected character ", d); r.errors++; i++; continue; }
            }
        }
        r.tokens.push_back({t, spelling, line, indent}); i += advance;
    }
    r.tokens.push_back({T_EOF, "", line, 0}); return r;
}

static bool read_file(const char *path, std::string &out) {
    FILE *f = fopen(path, "rb"); if (!f) return false;
    char buf[4096]; size_t got;
    while ((got = fread(buf, 1, sizeof(buf), f)) > 0) out.append(buf, got);
    fclose(f); return true;
}

#ifdef LEXER_STANDALONE
int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s <file.2b>\n", argv[0]); return 1; }
    size_t len = strlen(argv[1]);
    if (len < 3 || strcmp(argv[1] + len - 3, ".2b") != 0) { fprintf(stderr, "error: source file must have a .2b extension\n"); return 1; }
    std::string src;
    if (!read_file(argv[1], src)) { fprintf(stderr, "error: cannot open '%s'\n", argv[1]); return 1; }
    LexResult r = lex(src, argv[1]);
    if (r.errors) { fprintf(stderr, "%d error(s); not compiling.\n", r.errors); return 1; }
    for (const Token &t : r.tokens) {
        printf("%3d  %-13s ", t.line, tok_name(t.type));
        if (t.type == T_STRING) { putchar('"'); for (char c : t.text) { if (c == '\n') printf("\\n"); else putchar(c); } puts(""); }
        else puts(t.text.c_str());
    }
    return 0;
}
#endif
