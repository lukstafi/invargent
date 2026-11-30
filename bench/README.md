# Evaluation against CHC solvers and Liquid types

This directory holds the evaluation of #17: InvarGenT's results on its examples, set beside CHC solvers run on the same problems and beside DSolve's published results.

```bash
python3 bench/evaluate.py
```

The script builds InvarGenT, runs every program in `programs.tsv`, and writes `results/results.csv`, `results/results.md` and `results/toolchain.txt`. It needs Python 3 and z3. It also runs Eldarica (`eld`) and Golem (`golem`) when they are on `PATH`. Golem's column is wired but has not been run.

`bench/setup.sh` installs the other tools at the versions the results were produced with, and skips what is already there. It puts the native build of Eldarica 2.3, which needs no Java, in `~/.local/bin` (or `$PREFIX`), after checking the archive's SHA-256. With ghcup present (`brew install ghcup`), it installs GHC 9.14.1 and cabal 3.16.1.0 for the LiquidHaskell ports in `liquid/`. `bench/setup.sh --liquid` also builds LiquidHaskell and checks the ports; the versions are those of `liquid/cabal.project.freeze`. `--jobs` sets the number of programs run in parallel (default 4). The checker's limits are partly wall-clock, so a loaded machine can turn a verdict into "undecided". `python3 bench/evaluate.py liquid_bsearch filter` runs a selection, and `--tier dsolve` runs one tier.

## The benchmark set

`programs.tsv` lists every example that has an expected signature (`.gadti.target`). For each one it gives the tier, the flags the test suite runs it with, and a note.

- `dsolve`: the translations of the DSolve benchmarks and their variants.
- `gadt`: the other examples written before the November 2026 sprint, among them the AVL trees, the red-black rotation, the evaluators and `equational_reas`.
- `sprint`: the examples added on 21–23 November 2026. Each was written alongside the feature it tests.

`dsolve.tsv` holds Table 1 of the Liquid Types paper (Rondon, Kawaguchi, Jhala, PLDI 2008): program size, the manual annotation of the DML version, and the manual annotation DSolve needs. It is the source of the DSolve columns.

`liquid/` ports the eleven InvarGenT examples of those benchmarks to LiquidHaskell, and `liquid/check.py` counts the annotation each port needs and shows that every counted line is needed. It writes `liquidhaskell.tsv`, the source of the LiquidHaskell column. `liquid/README.md` gives the counting rules and the places where a port departs from its example.

## What the CHC solvers are asked

`invargent -horn` writes the problem InvarGenT solves, as constrained Horn clauses in SMT-LIB 2. It starts from the answer the checker of #16 has accepted.

- **The type shapes are given.** They are InvarGenT's answer, including which index positions share a variable. A Liquid-types tool also starts from a shape, the Hindley–Milner type, so this is the same split of work.
- **The numeric constraints are unknown.** Each inferred precondition and each constraint of an existential type becomes an uninterpreted predicate over the indices of its type. An index position that holds a term, such as `Num (n + 1)`, gets a fresh variable, so the predicate also has to say what the term was. A nested definition's predicate ranges over the indices of the definitions around it, whether or not InvarGenT's answer mentions them.
- **The parameters of an existential type** are the variables they mention: `∃j[4 i + 1 ≤ j]. Num j` becomes a predicate over `j` and `i`. A fresh variable for `4 i + 1` would be undetermined at every call.
- **The package of a local `let … in`** has an existential type that no scheme mentions. Its parameters are the indices of the enclosing definitions and of the packages opened before it. The plain typing rules let them be chosen where the package is made; InvarGenT builds them from those indices by name, and the export does the same. When a parameter names no variable in scope, it stays a choice, and the clause has an existential head (the `liquid_fft_full` family).
- **A type scheme the source gives** stays as written. An annotated definition is identified by its location in the source, not its name, which a later definition can reuse.
- **A toplevel pattern binding** (`let f, g = …`) publishes a scheme for each variable. Each gets a predicate and, when no later item uses it, an entry; the binding's own scheme gets a predicate too.
- **The numeric sort is `Real`.** InvarGenT reasons over the rationals. Over the integers, `div2 : Num (2 n) → Num n` would make every odd argument an error. Under the default integer target, the operands of a guard are integers (`is_int`), as in the checker.
- **The integer reading** (`-horn_int`) is for solvers whose rational arithmetic fails. Eldarica 2.3 cannot convert `(/ 1.0 2.0)` or `is_int`, then runs past its own time limit, and prints its rational models with `Int` arguments and ill-sorted atoms. In this reading every index is an `Int`, each linear atom is multiplied up to integer coefficients, and an integrality premise becomes an equation with a fresh integer. For ordinary clauses it is a relaxation. Restricting a universal clause to the integers weakens it, and where the export solved an equation such as `2 n = k` for `n`, the integer clauses keep `2 n = k` as a premise, and so do not require `k` to be even. An existential head is the exception: an integer witness is harder to find than a rational one. InvarGenT's answer fails the integer reading of `oblique_guard` for that reason; its clauses are not ordinary CHC, and no solver runs on them. The table checks InvarGenT's answer against both readings. Spacer runs on both, which separates the solver from the encoding.
- **Where the search starts.** A CHC solver finds some solution, not the weakest one, and a predicate that occurs only in premises can be false. So each definition that no later definition uses starts from the precondition InvarGenT inferred for it (`-horn_entry inferred`). The solver has to find the other predicates, so that these definitions are safe on all of that domain. `-horn_entry any` asks for safety on every input instead, and `-horn_entry none` leaves only the tests.

The export reuses the checker's generator for the plain typing rules and its one-point elimination. It leaves out the checker's requirement that each scheme have some instance (`∃vs. P(vs)` over an unknown predicate), as it does wherever that requirement shows up; the entries are what keep a predicate from being vacuously false. It then substitutes the equations of a premise at every level, and chooses a type witness when only one is possible. Both steps preserve equivalence. An obligation still left with an existential around a predicate is an **existential head**. Ordinary CHC solvers do not accept one, so these programs get "not CHC" in the solver columns. CoAR's PCSat reads the same SMT-LIB with `exists` in a head. It is not run here yet, and it prints no model to check.

Two checks guard the export:

- **InvarGenT's answer solves the clauses** (`invargent -horn_check_answer`). Each predicate is defined as the constraint it replaced, and the clauses are checked with the checker's solver. The pinned parameters of local packages are a choice of witness, and this check shows the choice asks no more than InvarGenT solved.
- **A solver's solution passes InvarGenT's check** (`invargent -horn_model`). The solver's `define-fun`s and the exported clauses go to a new solver process.

## Columns

- `InvarGenT`: accepts, rejects, checker rejects (the checker of #16 refutes the answer or cannot decide it), or timeout.
- `expected type`: the signature equals the `.gadti.target`, up to layout.
- `annotations`: type annotations on definitions in the source. The claim is none.
- `predicates`, `existential heads`: from the header of the exported file.
- `answer solves clauses`: the result of `-horn_check_answer`, on the Real clauses (and in the CSV, `answer_solves_int`, on the integer reading).
- `spacer`, `spacer_int`, `eldarica`: Spacer on the Real clauses, Spacer and Eldarica on the integer reading.
- per solver: `sat` (solved), `unsat`, `unknown`, `timeout`, `not CHC`, `nothing to infer` (the source gives every numeric constraint), or `no numeric constraint`. Then the solver's time, and whether its solution passes InvarGenT's check.

## Limits

InvarGenT gets 180 s per program, the limit of the review drivers of #10. Each CHC solver gets 60 s. The machine and the versions are recorded in `results/toolchain.txt` and at the top of `results/results.md`.
