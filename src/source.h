#pragma once
// Source files of the program being compiled. A token's (and so an AST node's) `line`
// carries its file too: file index << 20 | line number, so file 0 (the main file) has plain
// line numbers.
#include <string>
#include <vector>

inline std::vector<std::string>& sourceFiles() {
    static std::vector<std::string> files;
    return files;
}
constexpr int FILE_SHIFT = 20;
inline int fileOf(int line) { return line >> FILE_SHIFT; }

// "line 3", or "line 3 of lib/vec.mmr" in an included file.
inline std::string lineStr(int line) {
    std::string s = "line " + std::to_string(line & ((1 << FILE_SHIFT) - 1));
    size_t f = (size_t)fileOf(line);
    return f == 0 || f >= sourceFiles().size() ? s : s + " of " + sourceFiles()[f];
}

// Code in a `.dmmr` ("dangerous") file is trusted: its conversions aren't restricted and
// the analyzer reports nothing in it. Declared types are taken as true.
inline bool dangerous(int line) {
    size_t f = (size_t)fileOf(line);
    if (f >= sourceFiles().size()) return false;
    const std::string& p = sourceFiles()[f];
    return p.size() >= 5 && p.compare(p.size() - 5, 5, ".dmmr") == 0;
}
