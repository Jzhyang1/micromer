#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include "analyzer.h"
#include "cgen.h"
#include "interpreter.h"
#include "parser.h"

int main(int argc, char** argv) {
    bool effects = argc == 3 && std::strcmp(argv[1], "--effects") == 0;
    bool emitC = argc == 3 && std::strcmp(argv[1], "--emit-c") == 0;
    if (argc != 2 && !effects && !emitC) {
        std::cerr << "usage: " << argv[0] << " [--effects | --emit-c] <file.mmr>\n"
                  << "  --effects  print each function's published effect summary instead of running\n"
                  << "  --emit-c   print equivalent C (after all checks pass) instead of running\n";
        return 1;
    }
    const char* path = argv[argc - 1];
    if (!std::ifstream(path)) {
        std::cerr << "cannot open " << path << "\n";
        return 1;
    }

    Program prog;
    try {
        std::set<std::string> seen;
        prog = Parser(lexFile(path, seen)).parse();
    } catch (const std::exception& e) {
        std::cerr << path << ": compile error: " << e.what() << "\n";
        return 1;
    }
    std::vector<std::string> diags = Analyzer(prog).run();
    for (auto& d : diags) std::cerr << path << ": static check error: " << d << "\n";
    if (!diags.empty()) return 1;

    if (emitC) {
        std::cout << CGen(prog).run();
        return 0;
    }
    if (effects) {
        for (auto& f : prog.funcs)
            if (f.body) std::cout << Analyzer::describe(prog, f) << "\n";
        return 0;
    }
    try {
        return (int)Interpreter(prog).run();
    } catch (const std::exception& e) {
        std::cerr << path << ": runtime error: " << e.what() << "\n";
        return 1;
    }
}
