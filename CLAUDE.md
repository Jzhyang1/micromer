# micromer

A small C-like language: a tree-walking interpreter plus a static checker. The checker has
range-bounded unsigned ints and per-function effect summaries. The whole compiler is headers
included from `src/main.cpp` (C++17, no dependencies).

## Build and test

`cmake` is not installed on the dev machine, so compile directly:

    clang++ -std=c++17 -Wall -Wextra -g -o build/micromer src/main.cpp
    build/micromer examples/demo.mmr             # check, then run
    build/micromer --effects examples/bounds.mmr # check, then print function summaries (doesn't run)
    build/micromer --emit-c examples/demo.mmr    # check, then print equivalent C (doesn't run)
    tests/run.sh build/micromer                # whole suite

Source files use the `.mmr` extension; trusted ("dangerous") files use `.dmmr`. `tests/run.sh` requires every `examples/*.mmr` to pass and run. If `cc` exists, it also requires each example's `--emit-c` output to compile with `-Wall -Werror` and print the same output with the same exit code. Files containing `no-c-run` (e.g. ones that write to device addresses) are only compiled. Included files live in subdirectories (`examples/lib/`, `examples/hw/`, `examples/errors/inc/`), so they are never run on their own. Each `examples/errors/*.mmr` must be
rejected with the text on its `// expect: ...` line. When you add a check, add an error example
for it. Exit codes: 1 for parse, static-check, or runtime errors; otherwise `main`'s return value.

## Pipeline (src/)

| File | Role |
|---|---|
| `source.h` | Table of source files. A `line` is `file << 20 \| line`; `lineStr` formats it, `dangerous` says whether it is in a `.dmmr` file. |
| `lexer.h` | Tokens. Two-char puncts include `->`. `lexFile` lexes a file and splices in its `#include`s. |
| `parser.h` | Parser **and** type checker (const/`mut` rules, pointer compatibility). Produces a typed, name-resolved `Program`. Throws `runtime_error("line N: ...")`. |
| `ast.h` | `Type`, `Expr`, `Stmt`, `Function`, `Program`, plus `Cond`/`Summary` (published effects) and `typeStr`. |
| `bounds.h` | Strided-interval domain `Bound {lo, hi, stride}` with `join`, `meet` (exact, via CRT), `clampLo/Hi`, `arith`. |
| `tanalyzer.h` | Base class `TAnalyzer`: locations (`Key`), `State`, loans, conversions (`convert`/`targetCheck`), writes (`assign`/`write`), escapes, and `describe`. |
| `analyzer.h` | `Analyzer : TAnalyzer`: control flow, expressions, calls, element facts and the summary fixpoint (see below). Collects all diagnostics and fills in `Function::summary`. |
| `interpreter.h` | Runs on a flat byte array. Bounds are purely static; the only runtime parts are `x in lo:hi` and a backstop array-index check. |
| `cgen.h` | C backend (`--emit-c`). Drops ranges and qualifiers and spells out the interpreter's integer semantics (see below). |

Memory model: every variable gets whole 8-byte slots (one, except arrays and structs: `storageOf`). Struct fields
also take whole slots each (arrays inside are packed). Locals are addressed by frame offset, and a
function never reuses an offset, even across block scopes, so the offset identifies the variable.
Globals are addressed by absolute address; address 0 is null. Function pointers are tagged
indices. Integer literals have type `uint64_t`.

## Language features added on top of the base C subset

- **Bounded uints:** `uint32_t:lo:hi:stride` (stride defaults to 1) is a *number* in
  `{lo, lo+stride, ..., hi}`. Plain `uint32_t` is a *bit set*: it wraps and is never checked.
- **Lattice:** `+` gives `lo1+lo2 : hi1+hi2 : gcd(s1,s2)` and errors if it may exceed the max.
  `-` errors if it may go below 0. `*` is exact when one side is a constant; otherwise the
  stride is `(s1|lo1 ? s1 : 1) * (s2|lo2 ? s2 : 1)`. `/` gives `lo1/hi2 : hi1/lo2 : 1` and
  errors if the divisor may be 0. `%` behaves similarly. These checks only apply when **both**
  operands' static types are bounded; the parser sets `Type::bounded` on such expression types.
  Literals, comparisons, `!`, `&&`, `||` and `in` are bounded. Bitwise ops and unary `-`/`~`
  are plain.
- **`x in lo:hi`** (or `lo:hi:stride`): a runtime range test (`EK::In`) that also narrows `x` in
  the true branch. The width is `x`'s; `Expr::test` is a bounded type built from it. Comparisons
  narrow too.
- **`ensures` (function contracts):** `void twice(uint32_t:1:16 comut* n) ensures *n in 2:32:2`,
  or several joined by `&&`, optionally in parentheses. It is part of the function's type
  (`Type::ensures`, a list of `Cond` sorted by parameter), so prototypes, definitions and
  function pointer types must agree (`sameType`; a definition must match its prototype). For
  now each item is `*p in lo:hi` for a `comut` pointer to an int: the pointee's *exit range*.
  The callee must leave `*p` there (`checkExits`), and callers assume it after the call, also
  through a function pointer. While the call runs, `*p` may hold the hull of its entry and exit
  ranges (`viewOf(ft, i)`; `pointeeOf` finds such a location, and `assign`/`convert` take the
  hull as `view`).
- **`effects (...)` (declared effects, decided with the user):** a second clause after the
  parameter list, in either order with `ensures`, and part of the function type
  (`Type::effects`, an optional `Summary`; prototypes and definitions must agree). It lists what
  the function may do beyond reading its arguments and frozen data: `*p written`, `*p read`
  (any RefSlot: `a[]`, `*s.next`), `g written`, `g read`, `p escapes`, `p escapes into *q`,
  `p returned`, and `unknown written` / `unknown read` (memory of unknown reach, any global,
  I/O; `unknown` is only a keyword there). `effects ()` means none of it; an omitted clause
  means *not declared*. It is a separate keyword from `ensures` because `ensures` promises and
  `effects` only permits.
  - A definition in a normal file is checked: its computed summary must fit (`uncovered`, in
    `run`). Callers still use the computed summary, which may be smaller.
  - In a `.dmmr` file, or without a body, the list is trusted and used as the summary.
  - A function pointer type with a list is called as if it were the callee's summary, so it may
    have escaping parameters. Without a list, calls assume anything except escapes
    (`topSummary`). Converting a function (`Val::fn`, its computed summary) or a function
    pointer to such a type checks that its effects fit (`convert`). A list is not covariant in
    the parser: `sameType` ignores it, and the analyzer does the subsumption.
  - Func types keep their parameter names (`Type::names`) for these labels and messages.
- **Qualifiers:** on a variable, `mut` means assignable. On a pointee, `T*` is *frozen* (nothing
  may change it while the pointer exists), `T mut*` is a read-only view of data that may change,
  and `T comut*` is a writable view (`Type::comut`, which implies `mut`). A frozen pointer can
  only be made from `&x` (or `&a[i]`, `&s.f`), which *freezes* `x` (or just the fields it covers). `comut` is rejected on variables.
  Writes go through `Parser::writable`: a variable needs `mut`; a pointee or array parameter needs
  `comut`. `&x` of a `mut` variable has a `comut` pointee.
- **`volatile`** (`Type::vol`) is written next to `mut`/`comut`, in either order:
  `uint32_t:0:255:1 comut volatile* reg`. It is for memory-mapped I/O and only affects
  `--emit-c`; the analyzer and interpreter ignore it. The type checker applies C's rule: a
  pointer may gain `volatile` on its pointee but not lose it (`.dmmr` files may, and the C
  output then casts). A `volatile` struct makes its fields volatile (`fieldIn`).
- **No casts, no `void*`.** `(T)x` is a parse error, and `void` is only a function return type (`validate`).
- **Includes:** `#include "file"` is spliced in at the token level by `lexFile`, anywhere,
  relative to the including file. It is included once (by `realpath`), like `#pragma once`.
  Diagnostics in an included file read `line N of path`; the main file keeps `line N`.
  Strings exist only for this (`Token::Str`).
- **`.dmmr` (dangerous) files:** their declarations are trusted, not verified.
  - In such a file, `checkAssign` lets any int or pointer convert to any int or pointer, e.g.
    `uint32_t:0:255:1 comut* reg = 0x40011004;`.
  - The analyzer reports nothing there (`err` checks `dangerous(line)`), and it carries on
    with the declared types, which is how it continues after errors anyway.
  - Summaries are still computed. A pointer made from an int, or converted between unrelated
    types (`compatible`), has unknown targets, so writes through it are global effects.
  - `mut`/`comut` rules on assignment and pointer arithmetic are not relaxed.
  - Code in a normal file that uses a `.dmmr` declaration is checked against it as usual.
  - The interpreter keeps addresses beyond its memory in a sparse `device` map (reads give
    the last write, or 0). `--emit-c` casts such conversions through `uintptr_t`.
- **Per-environment bodies (decided with the user):** a definition may give one body per
  environment instead of one block, chosen like `#if/#elif/#else`:
  `uint64_t cycles() effects (...) for aarch64 { ... } for sim { ... } else { ... }`.
  Environments are `sim` (the interpreter) and the architectures in `architectures()` (ast.h,
  with their C preprocessor conditions). `else` is the portable fallback and comes last. The body
  is a Block holding one `SK::Env` statement (`body` = arms, `envs` = their names).
  - The interpreter runs `sim`, or else `else`, or fails at runtime if there is neither.
  - The analyzer checks every arm from the same state and joins them, so callers see the union.
    Arms are allowed in normal files too, where every arm is checked.
  - `--emit-c` writes `#if defined(MMR_SIM)` (what the interpreter runs) first, then one
    `#elif` per architecture, then `#else` (the `else` arm, or `#error`). `tests/run.sh`
    compiles for the host, which checks the host architecture's arm, and runs a `-DMMR_SIM`
    build, so that build models the interpreter.
- **Inline `asm`:** `asm [volatile] ("template" : "=r"(out), ... : "r"(in), ... : "memory", ...);`,
  using GCC extended-asm syntax and emitted as `__asm__ volatile`. It is only allowed in a `.dmmr`
  file and only in an architecture's arm, never in `sim` or `else`, so the interpreter never
  meets one. A function that uses it must declare `effects (...)`, because nothing can compute a
  summary for assembly. Operands are ints or pointers, and outputs must be writable lvalues. The
  analyzer gives outputs their type's whole range (an unknown target for pointers) and treats a
  `"memory"` clobber as reading and writing unknown memory. Template strings are copied verbatim.
- **Atomics (decided with the user):** `atomic` is a qualifier on ints and pointers, written
  with `mut`/`volatile` (`Type::atomic`). It is rejected on structs (make the fields atomic), on
  by-value parameters and on return types. A pointer can neither gain nor lose `atomic` on
  its pointee, not even an array parameter. `.dmmr` files may convert anything, as usual.
  - Outside a `.dmmr` file, atomic data can be declared (also as struct fields or array elements) and
    initialized, but the only other use is `&x`. Pointers to atomics are ordinary values, but
    can't be dereferenced. `Parser::full` walks each whole expression for this, and
    `checkAssign` rejects copying a struct with atomic leaves, including by-value arguments.
    The analyzer therefore never sees an atomic's value in checked code.
  - In `.dmmr` files, the builtins (`EK::Atomic`, with `op` and `orders`) are `load(p, o)`,
    `store(p, v, o)`, `exchange(p, v, o)`, `cas(p, &expected, desired, o_ok, o_fail)` (returns
    0/1; on failure it writes the value it saw to `*expected`), `fetch_add/sub/and/or/xor(p, v, o)`
    (they wrap and return the old value) and `fence(o)`. Orderings are C11's, and invalid ones
    are rejected. They are names, not keywords: a declaration with the same name wins. A function
    that uses them must declare `effects`, as with `asm` (`Parser::opaque`).
  - Plain reads and writes of atomics are allowed in `.dmmr` files (trusted).
  - Interpreter: single-threaded, so each builtin is just the operation. C: `atomic` is dropped,
    and the builtins become `__atomic_*`. Analyzer: operands and results are their type's whole
    range, and an acquiring ordering `clobber`s.
  - Lock wrappers should declare `unknown read, unknown written`, so callers forget what other
    threads may have changed (`examples/hw/sync.dmmr`). Data shared between threads must not be
    frozen in checked code, because frozen data survives that.
- **No pointer arithmetic.** Pointers support only `*`, `->`, `=` and comparisons; `p + n`,
  `p - q` and `p[i]` are rejected. So a pointer always points at the start of what its
  target key names, which is what makes `extends` upcasts and the analyzer's targets sound.
- **Fixed-size arrays:** `uint32_t:0:9:1 mut a[4] = {1, 2};` (`Type::Array`, `count`, element
  in `base`). Elements without an initializer start as 0. They are one-dimensional only; arrays of
  arrays, pointers to whole arrays and returning arrays are rejected by `Parser::validate`. There is
  no array-to-pointer decay: an array-typed expression may only be indexed (`EK::Index`) or passed
  to an array parameter of the same size. `Parser::val` rejects every other use. Use `&a[i]` for a
  pointer. Array parameters (`uint32_t a[4]`) have `Type::ref` set: the slot holds the caller's
  address; their element qualifiers act as pointee qualifiers (`uint32_t comut a[4]` to write).
  Every index must provably be in `0:N-1`.
- **Structs:** `struct S { uint32_t:0:9 mut x; T t; uint8_t mut a[4]; S* next; };` at top
  level only. Use `s.x`, `p->x`, and `s = t` to copy. Initializers like `{1, {2, 3}, {4}}` give
  nested aggregates their own braces; missing parts are 0. The parser flattens them into
  `Stmt::init` (`Init`: byte offset, leaf offset, C designator path).
  - **Field mutability (decided with the user):** a field can change only if it is declared
    `mut` *and* its holder is writable (`mut` variable, `comut` pointee, writable array element).
    `fieldIn` computes this. `writable` is `ownStorage(e) ? mut : comut`, and a field that isn't
    `mut` is stable everywhere, even behind a `comut` pointer. `comut` on a field is rejected.
    Whole-struct assignment needs every field to be writable.
  - **Typedef:** every `struct Foo` in the file makes `Foo` alone a type name everywhere in it,
    even before that point (`parse` prescans the tokens; `isTypeName`). Variables and functions
    can't share a struct's name (`needName`).
  - **`struct B extends A { ... }`:** B's `fields` start with a copy of A's, at the same offsets
    (`StructDef::base`, `inherited`), so initializers are brace-elided. A `B*` converts to a
    *frozen* `A*` only (`checkAssign`; decided with the user for now, and `B comut*` to `A mut*`
    would also be justified). By value, arrays and function signatures stay exact: no slicing.
  - **By value:** structs can be passed as arguments (the frame slot is `storageOf`; the
    interpreter copies the bytes), but not returned. A struct is not otherwise a value (`val`
    rejects it). Struct-valued expressions evaluate to their address in both the interpreter and
    the analyzer.
  - Pointers to a struct that isn't defined yet are fine, but by-value use needs the
    definition, and every struct must eventually be defined.
- **Summaries** (`Summary` in ast.h; `--effects` prints them via `Analyzer::describe`):
  - effects: effectless, conditionally effectless (a conjunction of `param in lo:hi` /
    `*param in lo:hi` that guarantees no effects), or effectful on specific mutable globals
    (`writeGlobals`, by the whole variable's address: `globalOwner`), memory of unknown reach
    (`writeUnknown`), and/or `*param` / `param[]` / `*param.field`;
  - reads of data that can change: mutable globals, changing pointees (not frozen ones), and
    unknown memory. *Stateless* means effectless and reading nothing that can change;
  - escapes: for each pointer/array parameter, whether it may be stored in a global, stored
    into another parameter's pointee (`*q`), or returned. `retOther` means a returned pointer
    may point somewhere other than an argument.
  - All three name pointees by **RefSlot** (`refSlots(ft)` in ast.h). A slot is a pointer or
    array parameter, `slotId(i, 0)`, or a pointer field of a by-value struct parameter,
    `slotId(i, fieldOffset)`. So `s.next` gets its own writes/reads/escape entry. An array of
    pointer fields is one slot, and its pointees are joined.

## How the analyzer works (tanalyzer.h, analyzer.h)

- **Locations (`Key`):** the current function's locals (frame offset), globals (`GLOBAL + addr`),
  and each RefSlot's pointee (`paramKey(slot)` = `PARAM + (slot << 24)`; `slotOf` inverts it). `State.vars` maps a `Key` to `Val`, a
  `Bound` for ints or a `PtrSet` of targets for pointers. **A missing key means "anything its
  invariant allows"**, so `erase` is how you forget a location.
- **Structs** are not locations: each scalar *leaf* (`leaves()` in ast.h) is. Its key is the
  variable's key plus the leaf's offset, and `declare` registers it with a name like `s.pos.x`
  or `p->x`. The 24-bit shift in `paramKey` leaves room for these offsets. A
  pointer to a struct targets the struct's key, which is also its first leaf's key; the
  pointer's type tells them apart. `cover(t, pointee)` expands a target to every leaf, and it
  is used for conversions (`targetChecks`), aliasing, call effects and reads. `addressOf`
  gives an lvalue's `PtrSet`; `Member` shifts it by the field offset. Struct copies load and
  store leaf by leaf. Leaves inside arrays (arrays in structs, arrays of structs) are joined
  array locations. Element facts key on every index along the path (`indexes`), so
  `pts[k].x` narrows.
- **Arrays** are a single location whose `Val` is the join of all elements. `cell(k)` gives the
  element type. Writes are therefore always weak updates, `lvalKey` never narrows an array, and a
  pointer pinning one element pins them all. `element()` checks the index and returns the array's
  `PtrSet`. Array parameters work like pointer parameters (a RefSlot); `isRef` covers both.
- **Element facts** (`State::facts`): `a[e]` may be narrowed by `in` or a comparison when `e` is
  stable (`canon`: constants, scalar variables, arithmetic, and calls to *stateless* functions).
  A fact is keyed by array and canonical `e`, and stores the deps (variables in `e`) and `e`'s
  range. It is dropped when a dep or the array is written (`invalidate`), on clobbers, at joins
  where it doesn't hold on both sides, and when widening. `storeElement` keeps facts whose
  index range can't overlap the written one, and records the written value.
- **Loans** (`State::loans`, after Rust's borrow checker but without lifetimes): each stored
  pointer to a location records a `Loan` of kind `Freeze` (`T*`), `View` (`T mut*`) or `Write`
  (`T comut*`), with the range it assumes if that narrows the location. A key that is present,
  even with no loans, means the address is stored somewhere (`escaped`). `lent`, `writer` and
  `pinned` query them; joins take the union. Borrows for a call aren't recorded.
- **Stable vs exposed:** `stable(k)` is true for const data, frozen pointees, and anything with a
  `Freeze` loan. `clobber`/`aliasClobber` never forget stable locations. A write to a parameter
  pointee forgets globals but not other parameter pointees, because every call rejects a
  writable argument that aliases another one; a write to a global forgets both. This is why frozen
  pointers are precise across calls.
- **Invariant:** a location's declared range, met with the range of every loan (its *pins*). For a parameter pointee it's
  the hull of its entry and its `ensures` exit range.
- **Control flow:** `if` evaluates the condition, then runs `refine(state, cond, true/false)` on
  each branch, then joins them. `while` iterates quietly to a fixpoint (widening to the
  invariant after 3 rounds), then does one reporting pass.
- **Writes:** every change to a location goes through `write` (loan checks, strong or weak
  update, effects, alias clobbering). `assign` converts a value and writes every target of an
  lvalue; plain, `*p`, field and element assignments, and struct copies all use it. A callee's
  exit range is written with `checked`, because it was checked against the location when the
  argument was converted.
- **Errors:** errors are suppressed while `quiet > 0`; the summary rounds, loop iterations and
  `pure()` all use this. Only the final pass in `run()` reports.
- **Pointer conversion modes** (`targetCheck`):
  - `Mode::Borrow` (call arguments, returns): checks the write view, and that the target's current value is
    within the pointer's entry range.
  - `Mode::Store` (declarations and assignments of pointers): also **pins** the target. Every
    later write to it must fit the pointer's range, and all mutable pointers to one variable must
    use the same range. Mutable pointers to globals must use the global's exact declared range.
  - **Freezing** (`freeze`): converting to a frozen pointee requires no `Write` loan on the
    target, and is impossible for a changing parameter pointee. In Store mode the target gets a
    `Freeze` loan for the rest of its life; any write, or any new `comut`
    pointer, is then an error. In Borrow mode the freeze lasts only for the call. A mutable
    global may be frozen only for a call to a callee that doesn't write globals.
- **Pointer view rule:** writes through a pointer must stay within the target's invariant, and
  the user-facing subset check is `pointer range ⊆ variable range`. This deliberately reverses
  the divisibility direction written in the original task text (see below).
- **Calls:** arguments are converted in Borrow mode, or in Store mode if the callee publishes
  that the parameter escapes. Each argument borrows what it points to for the call (`borrows` in `call`): a writable borrow
  conflicts with any other borrow of the same location, and a frozen borrow of a mutable global
  with a callee that may write *that* global. The callee's escapes
  are replayed on the arguments (`escape`/`escapeInto`), and its published reads are added to
  the caller's. The site summary is the callee's summary, or nothing if its conditions are met by the
  arguments; calls through a function pointer get the pointer type's `effects`, or `topSummary`. A written pointee becomes the exit
  range (strong update), or is erased if its target is unknown. A global effect `clobber`s
  globals, parameter pointees and escaped locals.
- **Summaries:** `run()` starts every function as effectless and re-summarizes until nothing
  changes; this handles recursion. `summarize` searches combinations of the `in` tests on
  parameters found in the body (budget of 256). It keeps the weakest combination (fewest
  conditions, then widest ranges) under which a quiet re-analysis finds no effects.
- **Escapes** (`escape`): storing a pointer into a global, through a non-local pointer, or
  returning it records an escape for any parameter pointee it points to. If it points to one of
  this function's *locals*, it's an error, because the pointer would dangle. A function with
  escaping parameters can only become a function pointer whose type declares those escapes, so
  calls through any other function pointer may treat their arguments as borrowed.

## C backend (cgen.h)

The interpreter computes in `uint64_t` and masks to the result width, and literals are
`uint64_t`. C's unsigned arithmetic already matches that for 4- and 8-byte results.
1- and 2-byte operands are widened to `uint32_t` and the result is cast back, so they never
promote to signed `int`. Shifts are done in `uint64_t` with `& 63`. Comparisons need no casts.
Every aggregate initializer, and every global initializer, becomes zero-init plus assignments
in source order (globals in `mmr_init_globals`, which runs first). This keeps evaluation order
and lets globals be initialized by calls. `struct B extends A` becomes a C struct whose first member is `struct A mmr_base`.
Inherited fields are spelled through it (`field`, `cpath`), and an upcast is `&p->mmr_base`
(`conv`, applied wherever a value is converted). The user's `main` becomes `mmr_main`. Names taken
in C get a `_` suffix (`id`). The C output does not reproduce operand/argument evaluation
order (unspecified in C), or the interpreter's runtime errors for plain-int division by zero
and null dereference.

## Decisions made with the user, and open points

- The user's spec for pointer bounds reads `lo1-lo2 | stride1 and stride1 | stride2`. It was
  implemented as a real subset (`s2 | s1`, `s2 | lo1-lo2`), and the user was told. Ask before
  changing it.
- The user's task text once wrote `x is ...`; only `in` is implemented.
- Pointer qualifiers were decided with the user: `T*` frozen, `T mut*` read-only view of
  changing data, `T comut*` (= the proposed `T (mut)mut*`) writable view. Casts were removed at
  the user's request.
- "No possible outstanding references" before freezing was implemented as no *stored writable*
  pointers. Stored read-only views don't block a freeze.
- When an escaping callee receives a frozen pointer to mutable data, the caller's variable is
  frozen for the rest of its life. The user's text left this to the programmer.
- Known limitations:
  - Pointers with unknown targets are checked only against their static types.
  - Storing a local's address anywhere marks it `escaped`, and storing a pointer to a local
    into an escaped location is then treated as storing it into a global. That is a false
    positive for `lp` in `L l = {&lp, &x}; link(l);` where `link` writes `x` into `*l.slot`.
  - If two branches pin the same variable to different ranges, the join keeps both loans, so
    later writes must fit their meet (if that is empty, the later loan is ignored). Neither case
    is reported.
  - Condition search only considers `in` tests that appear syntactically on parameters.
  - Array elements are joined into one value. Element facts narrow `a[e]` only for stable `e`.
  - Writes through pointers of unknown target are assumed not to hit frozen data.
  - Pointer fields inside a parameter's *pointee* (`p->next`) are unknown pointers; only
    by-value struct parameters get RefSlots for their pointer fields.
  - Copying a struct is a weak update for array fields, and copying through or into an array
    element drops element facts on every field.
  - Conditions (`in` search) don't look at struct fields.

## Future work

- Liveness: release freezes and pins when the last pointer that needs them is dead, not when
  the variable is dropped. Without this, one stored `comut` pointer prevents ever freezing a
  variable, and a frozen variable stays frozen until the end of its scope.
- Conditional escapes and reads, using the same `in`-condition search as effects.
- Contracts on fields (`ensures p->x in ...`) and struct-parameter pointer fields. Disjunctions
  in `ensures`/`effects` are not planned yet.
- Use a function's declared `effects` at direct call sites instead of its computed summary, if
  declared effects should be a stable API rather than just a bound.
- A call that writes specific globals still `clobber`s every exposed location; it could forget
  only those globals (and parameter pointees, which may alias them).
- Track exact global targets of returned pointers, instead of just setting `retOther`.
- Element facts over pointer derefs of frozen data, and per-element tracking for constant
  indexes.
- Returning structs by value (pointer fields would need per-field `retOther`/`ret` escapes).
- Upcasts other than to a frozen base pointer (e.g. `B comut*` to `A mut*`).
- Check the `sim` arm of a `.dmmr` function against its declared `effects`/`ensures`. It is the
  executable spec of the assembly.
- `--emit-c`: keep `const` for frozen/read-only pointees, and add temporaries to fix
  evaluation order where operands have side effects.
- Report pin conflicts at joins instead of silently keeping the narrower pin.

## Editor support

`editors/vscode/` is a grammar-only VS Code extension for `.mmr` and `.dmmr` files. VS Code 1.147 ignores
folders or symlinks placed in `~/.vscode/extensions/` by hand. Install by packaging a `.vsix` with
`npx @vscode/vsce@2.32.0 package` under Node 22 (vsce 3.x breaks on the installed Node versions) and running `code --install-extension`; `editors/vscode/README.md` has
the exact commands. When you add syntax to the parser, update
`syntaxes/micromer.tmLanguage.json` too (it now also knows `for <env>`, `asm`, and strings).

## Conventions

- Keep the code header-only and dependency-free, in the existing compact style. Comments explain
  *why*, not what.
- Diagnostics are `"line N: ..."`. When a fix is possible, say how (e.g. "check it with 'in'
  first").
- In `tanalyzer.h` and `analyzer.h`, call `::join(Bound, Bound)` explicitly, because the member
  `join(State, State)` hides it.
