#pragma once
#include <algorithm>
#include <cctype>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include "source.h"

struct Token {
    enum Kind { Ident, Num, Str, Punct, End } kind;
    std::string text;
    uint64_t value = 0;
    int line = 0;
};

inline std::vector<Token> lex(const std::string& src, int file = 0) {
    static const char* twoChar[] = {"==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "->"};
    std::vector<Token> toks;
    int line = file << FILE_SHIFT | 1;
    size_t i = 0;
    while (i < src.size()) {
        char c = src[i];
        if (c == '\n') { line++; i++; continue; }
        if (isspace((unsigned char)c)) { i++; continue; }
        if (src.compare(i, 2, "//") == 0) {
            while (i < src.size() && src[i] != '\n') i++;
            continue;
        }
        if (src.compare(i, 2, "/*") == 0) {
            size_t end = std::min(src.find("*/", i + 2), src.size()) + 2;
            for (; i < end && i < src.size(); i++) if (src[i] == '\n') line++;
            i = end;
            continue;
        }
        size_t start = i;
        if (c == '"') { // only used by #include
            size_t end = src.find_first_of("\"\n", i + 1);
            if (end == std::string::npos || src[end] != '"') throw std::runtime_error(lineStr(line) + ": unterminated string");
            toks.push_back({Token::Str, src.substr(i + 1, end - i - 1), 0, line});
            i = end + 1;
        } else if (isdigit((unsigned char)c)) {
            while (i < src.size() && isalnum((unsigned char)src[i])) i++;
            std::string text = src.substr(start, i - start);
            toks.push_back({Token::Num, text, std::stoull(text, nullptr, 0), line});
        } else if (isalpha((unsigned char)c) || c == '_') {
            while (i < src.size() && (isalnum((unsigned char)src[i]) || src[i] == '_')) i++;
            toks.push_back({Token::Ident, src.substr(start, i - start), 0, line});
        } else {
            std::string text(1, c);
            for (const char* op : twoChar)
                if (src.compare(i, 2, op) == 0) text = op;
            i += text.size();
            toks.push_back({Token::Punct, text, 0, line});
        }
    }
    toks.push_back({Token::End, "<eof>", 0, line});
    return toks;
}

// Lexes the file at `path` and splices in each `#include "file"` (relative to the including
// file), once per file, like `#pragma once`. Throws "cannot open" or a lexing error.
inline std::vector<Token> lexFile(const std::string& path, std::set<std::string>& seen, int includedAt = -1) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error((includedAt < 0 ? std::string("") : lineStr(includedAt) + ": ") + "cannot open '" + path + "'");
    char buf[PATH_MAX];
    seen.insert(realpath(path.c_str(), buf) ? std::string(buf) : path);
    std::stringstream src;
    src << in.rdbuf();
    int file = (int)sourceFiles().size();
    sourceFiles().push_back(path);
    std::vector<Token> toks = lex(src.str(), file), out;
    std::string dir = path.find('/') == std::string::npos ? "" : path.substr(0, path.rfind('/') + 1);
    for (size_t i = 0; i < toks.size(); i++) {
        const Token& t = toks[i];
        if (t.kind != Token::Punct || t.text != "#") {
            if (t.kind != Token::End || includedAt < 0) out.push_back(t);
            continue;
        }
        if (toks[i + 1].text != "include" || toks[i + 2].kind != Token::Str)
            throw std::runtime_error(lineStr(t.line) + ": expected '#include \"file\"'");
        std::string inc = toks[i + 2].text;
        std::string full = !inc.empty() && inc[0] == '/' ? inc : dir + inc;
        i += 2;
        std::string canon = realpath(full.c_str(), buf) ? std::string(buf) : full;
        if (seen.count(canon)) continue; // already included
        for (Token& x : lexFile(full, seen, t.line)) out.push_back(x);
    }
    return out;
}
