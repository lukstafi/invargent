Invariant Generation as Type Inference with GADTs and Existentials.

The thesis on the project: [GADTs for Reconstruction of Invariants and Postconditions, version April 11 2015](doc/lukstafi-phd-thesis.pdf).

**[Accessible slide-deck -- recommended starting point](doc/invargent-simple-slides.pdf)**

[Slide-deck with basics on the formalism, constraint derivation, basics on the algorithms, and a worked-out example](doc/invargent-types-slides.pdf)

The manual, the papers and the slides are in the `doc` directory. `doc/icfp27` holds the draft of a paper on checked inference and its evaluation. `doc/icfp27/gen_numbers.py` generates the evaluation numbers from the benchmark tables. Run `ocaml doc/icfp27/count_checker.ml .` to reproduce the checker size from `src/Checker.ml` and `src/Smt.ml`. The API pages are not tracked: `dune build @doc-private` generates them from the modules in `src/`, together with the module index at `_build/default/_doc/_html/invargent/index.html` (linked from `_build/default/_doc/_html/index.html`). `doc/index.mld` links each library's pages under `_build/default/_doc/_html/<library>@<hash>/` (`invargent_shared`, `invargent_infer`, `invargent_search`, `invargent_driver`, `invargent_test_manifest`) by URL; `Terms/index.html` under `invargent_shared@<hash>/` is the term language. `python3 -B doc/check_api_index.py _build/default/_doc/_html` checks that every index link resolves and every current private library page is listed. When incremental `@doc-private` builds leave stale pages behind after a library move or deletion, the check skips unlinked stale pages with a note unless `--fail-on-stale` is passed (as in CI); `dune clean` removes them.

After committing the final ICFP tables and generated TeX, run `python3 -B doc/icfp27/package_artifact.py DIR` with Python 3.11 or later in a checkout with the measured commit available. Choose an existing directory without an `artifact.zip`. The script reads the publication from HEAD and the compiler and examples from the revision in `results.csv`. It checks the anonymized files and replays the checker count and tables before creating the zip. Unpack it in a fresh directory and follow [the enclosed README](doc/icfp27/artifact.md). The archive includes the Lean modules that the paper cites and their imports. The tool name and measured revisions remain visible.

The `jca` directory holds the research notes on joint constraint abduction that grew out of §4.2 of the thesis. [Herbrand Constraint Abduction under Quantifier Prefixes](jca/Herbrand_JCA.md) is the index. The rounds, reviews, Lean proofs, patches and replay drivers are in `jca/agent-collab`. The notes are served as pages from [lukstafi.github.io/invargent/jca](https://lukstafi.github.io/invargent/jca/Herbrand_JCA.html).

The pages are rebuilt with `jca/scripts/build_jca_html.sh` and `jca/scripts/build_agent_collab_html.sh`. Both need `pandoc` and a checkout of [lukstafi.github.io](https://github.com/lukstafi/lukstafi.github.io) for the page template, found beside this checkout or through `SITE_DIR`. A worktree under `~/invargent-worktrees/` has no website checkout beside it, so set `SITE_DIR=~/lukstafi.github.io` there.

To test page selection and missing website files locally, run `python3 -B jca/scripts/test_build_html.py` with Pandoc on your path.

After rebuilding, run `npm ci --ignore-scripts` and `npm test` in `jca/scripts` with Node.js 20 or later. CI runs the same checks on the committed files. The first asks for a blank line before each list in the Markdown sources, since Pandoc can fold a list into the paragraph above it. The second reads the HTML. It compiles Pandoc math spans with MathJax 3 (base and AMS) and checks local fragment links against the published pages. This check stops each formula at its first undefined command, while a browser paints every undefined command red and continues. It therefore counts fewer failures than a browser shows markers: before PR #937, the check failed 38 formulas on the Round 50 page, where Chrome showed 90 red markers. Open the pages in a browser to check script loading and layout.

`jca/paper` holds a draft paper on the decidability results, written for FSCD 2027. From that directory, run `latexmk -pdf jca-finite-trees.tex` for the draft and `latexmk -pdf designated-proofs.tex` for the standalone proof section. Both use the LIPIcs class when installed and a stand-in layout otherwise. Open items print in red. Download the draft PDF from the `jca-finite-trees` artifact of a successful [Paper check run](https://github.com/lukstafi/invargent/actions/workflows/paper.yml) for your revision. The artifact uses the stand-in layout. Build with the LIPIcs class installed to check the submission layout. To verify the Lean names and their defining modules in the FSCD tables, run the [paper declaration check](lean/README.md#checking-paper-declarations).

The checks in `jca/agent-collab` rerun with `replay-all.py` in that directory. The Python checks need Python 3.13.4 or later (on Linux, 3.10 suffices for all but `replay_instrumented_test.py`) with the packages in its `requirements.txt` (z3-solver and sympy), and OCaml's `ocaml` to run the generated programs. Before starting any Python check, `replay-all.py` verifies that those packages import and exits naming any missing module when they do not. The drivers that take an InvarGenT executable run against `--compiler`:

```
python3 -m venv .venv && .venv/bin/pip install -r jca/agent-collab/requirements.txt
.venv/bin/python3 jca/agent-collab/replay-all.py --compiler _build/install/default/bin/invargent --logs replay-logs
```

Each driver names the revision its note describes. Run against another revision (`--revision`, by default this checkout's `HEAD`), a driver prints each program it compiles with the compiler's time, marks those whose behaviour differs from that revision, and still passes; it ends with one line starting `replay:`. Run against the revision its note names, a changed expectation fails the driver, as when the note was written. `replay_support.py` says exactly what report mode does. `--only <regex>` selects checks by file name, and `--save-programs <dir>` keeps every program a driver compiles, with its options, so that a set of programs can be timed or bisected across revisions without the drivers. A driver also gets the flags that add checks needing nothing but the compiler, such as review 39's `--interior`. Build the current numeric oracle with `dune build src/NativeOracle.exe` and pass `--numeric-driver _build/default/src/NativeOracle.exe` to add the numeric queries from reviews 41, 43 and 44. Run a review directly to select an older or patched executable. Each review note names the revision and patches for its historical replay. The checker's verdicts on some programs depend on z3's time limit (#39), so on a loaded machine pass `--check-timeout 60000`, which gives every compiler run `-check_timeout 60000`, the limit CI gives the tests.

To verify how a driver attributes a failed compile, `jca/agent-collab/replay_controls.py` runs one driver under an injected compiler failure (`--mode reject|export|tamper|stall|drop`, or `none` to inspect compiles), targeted by `--program`, repeatable `--option`, and 1-based `--occurrence` (or `all`). It logs every Python write to a `.ml` file through a `sitecustomize` audit hook, counts `ocaml` invocations through a `PATH` shim, and fails loudly if the target matches zero compiles or cannot apply to a `-no_ml` run. Pass `--expect-differs` to make it fail also when the driver's report does not list the injected compile as differing. Each `ocaml_runs` entry records an `attribution` value: `"output-path"` when a script probe (`ocaml [-noinit] FILE.ml`) or a stdin probe inside `replay_support.probe_source(FILE.ml)` matches the latest compile attempt on the same thread that targets `FILE.ml`; `"latest-compile"` when an undeclared `ocaml -stdin` probe falls back to the thread's latest compile attempt as a hint; and `null` when no matching compile attempt exists on that thread (including probes before any compile, declared or script paths never compiled on that thread, or non-direct launches such as `shell=True`). In report mode, `replay_support.py` uses the same output paths for failed direct `subprocess.run` probes with `check=True`. It looks only at compiles made through `subprocess.run` on that thread. An unmatched path leaves the failure under no program. Pass `--stall-timeout <seconds>` with `--mode stall` to cap compiler subprocess timeouts through `replay_support.compiler_timeout`. A post-export stall requires the selected compiler to emit the target artifacts before the wrapper blocks. Pass `--compare-base <rev>` (or `--base <rev>`) to extract `jca/agent-collab` from a git revision with `git archive` and compare it against the worktree in one command. `replay_controls_test.py` tests this script. Name one or more of its `test_*` functions as arguments to run only those.

On a shared M-series Mac in November 2026, the 70 Python checks that take no executable ran in about a minute together. In December 2026, on a shared Mac Studio against `master` with `--check-timeout 60000`, all 105 Python checks (49 standalone scripts and 56 compiler drivers, about 1,570 compiler runs, summed across disjoint `--only` shards) took on the order of half an hour. Individual drivers range from under a second to several minutes. After #74 stopped erasing ill-typed real-code arms, many cases in reviews 27–39 and 45 reject immediately, so reviews 14–15, 20–23 and 61 account for most of the runtime.

`--lean` also checks the 82 Lean files, compiling first the ones a sibling imports (about a minute together on the same shared Mac Studio once the mathlib cache is unpacked). It needs Lean 4.19.0 with mathlib v4.19.0, which `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in that directory pin. Set it up once in `jca/agent-collab` with `lake exe cache get`, which fetches the manifest's packages and downloads several gigabytes of mathlib (run `lake update` only to refresh the manifest). On macOS 27, any `lake` command that links an executable (`lake exe cache get`, `lake update`) fails with `dyld: __DATA_CONST segment missing SG_READ_ONLY flag` under the linker bundled in Lean 4.19. Linking with the system compiler works:

```
export PATH=$HOME/.elan/bin:$PATH
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.19.0
rm -f .lake/packages/mathlib/.lake/build/bin/cache
LIBRARY_PATH=$TC/lib:$TC/lib/lean LEAN_CC=/usr/bin/clang lake exe cache get
```

Prose in the notes and the documentation follows the style guide in [AGENTS.md](AGENTS.md).

`fleet-worker.sh wave prep` uses a wave-local `project.md` first. It otherwise reads the wave's `project_part`, normally [the project brief](.github/wave-brief.md), at the task's base and falls back to the remote-tracking default-branch tip if the file is absent.

InvarGenT is released under the GNU General Public License, version 2 or (at your option) any later version; the text is in [LICENSE](LICENSE).

Building needs OCaml 5.5 or later (tested on 5.5.1), Dune and the `num` package; the default build and the tests also need `ounit2` (`opam install . --deps-only --with-test` installs the OCaml packages, and `--with-doc` adds `odoc`). The test build uses `python3` to record the CLI digest. `dune test` also uses it for the checks in `doc/dune` and `doc/icfp27/dune`, which need Python 3.11 or later.

```
dune build              # build _build/install/default/bin/invargent and the test executables
dune build @install     # build only the executable (without ounit2)
dune test               # run the tests, one worker process per processor
dune install            # optionally, install invargent into the current opam switch
dune build @pdf         # build doc/invargent-manual.pdf and check the frozen design document
dune build @manual-check # replay the manual's CLI transcripts and check numeric defaults against -help
dune build @paper       # rebuild doc/icfp27/paper.pdf and its numbers (needs OCaml, Python 3 and the TeX packages below)
dune build @paper-check # check the same build in a sandbox without updating the draft files
dune build @paper-lag   # warn if paper.pdf was built from other inputs (needs Python 3, not TeX)
dune build @doc-private # build the API documentation and module index into _build/default/_doc/_html with odoc warnings fatal
dune build @api-index-check # build @doc-private and check that doc/index.mld links every module page (needs odoc, Python 3)
dune clean              # remove the build directory
```

These builds check that every row the numeric solver adds or solves is sorted by the variable order in use, and stop with `Unsorted_row` when one is not. `dune build --profile release` leaves the check out, and `invargent -build_profile` prints which profile a compiler was built with.

Edit the [manual](doc/invargent-manual.tex) in LaTeX. `dune build @pdf` runs LuaLaTeX through `latexmk` so readers can copy the Unicode symbols in code examples. On Debian or Ubuntu, install `texlive-luatex` even if `lualatex` is already on your PATH. It supplies `luaotfload-tool`. The `lmodern` package and its font dependency supply the Latin Modern setup. If you cannot install these packages, download the `invargent-manual` artifact from a successful [Paper check run](https://github.com/lukstafi/invargent/actions/workflows/paper.yml) for your revision. The [design document](doc/invargent.pdf) describes the 2015 solver with amendments from December 2026 on orders, lattices, written type schemes and the iteration schedule. `@pdf` checks [its source](doc/invargent.tex) with pdfLaTeX in a sandbox and leaves the archived PDF in place.

CI runs `@api-index-check` on slice 1. Run it before you push a change that adds, moves or removes a module. Dune can leave the pages of a removed module or library in the build directory. The check fails on such a page and names it, and `dune clean` clears it.

CI runs `@manual-check` on slice 1. To run it locally, put Python 3, OCaml, Z3 and a `timeout` command with `-k` support on your path.

The paper's two aliases run pdfLaTeX through `latexmk`. Together with `@pdf`, they need these packages on top of TeX Live's `scheme-basic`:

```
tlmgr install latexmk acmart booktabs caption cmap comment environ everyshi \
  fancyvrb float fontaxes fontname hyperxmp ifmtarg inconsolata kastrup \
  libertine mathpartir microtype mmap mweights ncctools newtx newunicodechar \
  pgf tcolorbox totpages trimspaces upquote xcolor xkeyval xstring \
  accsupp collection-luatex fontspec geometry lm lm-math stmaryrd
```

On Debian or Ubuntu, the advisory `Paper check` workflow installs this list to build the manual, check the ICFP draft and build both FSCD PDFs. The FSCD proof wrapper always uses `plainurl.bst`, supplied by `texlive-bibtex-extra` (TeX Live's `urlbst` package). The main FSCD draft uses `plainurl.bst` with LIPIcs and `plain.bst` in the stand-in layout.

```
sudo apt-get install latexmk texlive-latex-base texlive-latex-recommended \
  texlive-latex-extra texlive-fonts-extra texlive-science texlive-pictures \
  texlive-plain-generic texlive-publishers texlive-luatex lmodern texlive-bibtex-extra
```

`@paper` and `@pdf` give TeX a fixed date, so rebuilding unchanged sources with the same TeX installation gives the same bytes. Another installation may change them. `pdfinfo doc/icfp27/paper.pdf` names the TeX Live version behind the committed paper in its `Producer` field.

The committed `paper.pdf` can lag its sources, because only one machine, `mac-studio`, rebuilds it. `@paper` therefore writes `doc/icfp27/paper.pdf.sha256`, the digests of the PDF and of the inputs listed in `doc/icfp27/paper-inputs.sexp`. `dune build @paper-lag` compares them with the current files, and CI runs it on every pull request and every push to `master`. A mismatch puts a warning on the run that names the changed inputs, but the run still passes, so you can land a change to the inputs from any machine.

To clear the warning, run `dune build @paper` on `mac-studio` and commit the PDF and its digest file together, along with any generated TeX that changed. On any other machine, leave the warning up. If you ran `@paper` there, undo its PDF with `git restore doc/icfp27/paper.pdf doc/icfp27/paper.pdf.sha256` and commit the generated TeX. A digest file committed without its PDF warns too.

pdfLaTeX stops at the first file it cannot find. When the build fails, `doc/icfp27/build-paper.sh` names every required paper package whose file `kpsewhich` cannot find, so one install covers them all. Without `libertine`, `inconsolata` or `newtx`, `acmart` would fall back to Computer Modern with only a warning. The script fails the build on that warning too. The build reads `fontname` and `mmap` when they are present, but does not need them. It never needs `mweights`, which the LaTeX kernel has replaced since its 2020-02-02 release. The script checks for none of the three. The list comes from the files that pdfLaTeX's `-recorder` log names in a full TeX Live 2025 build, each mapped to its package. A build that had only `scheme-basic` and this list produced the same 33 pages in the same fonts. A new `\usepackage` in the draft adds its package here and to the script's list.

For a compiler-only build of a pre-Dune revision, start in a separate checkout
or source export. On `3804807~1`, use the OCaml 5 source edits from `ae3b6fd`
as a guide. Rename the identifier `nonrec` to `nonrecursive_branch`, replace
`Pervasives` with `Stdlib` and `Array.create` with `Array.make`, and use
`String.capitalize_ascii` and `String.uncapitalize_ascii` in place of the old
functions. Apply the library name changes to the embedded OCaml in any examples
you plan to run. Use `(lang dune 3.0)` for `dune-project` and add this
`src/dune`:

```lisp
(ocamllex Lexer)
(ocamlyacc Parser)
(executable
 (name InvarGenT)
 (modules (:standard \ Tests TermsTest InferTest OrderSTest NumSTest
            AbductionTest DisjElimTest InvariantsTest InvarGenTTest))
 (libraries num)
 (flags (-g)))
```

`dune build src/InvarGenT.exe` produces `_build/default/src/InvarGenT.exe`.
The recipe stops at the compiler executable. To run the old test suite,
port its OUnit dependencies and see `ae3b6fd` for the changes to comparisons
of printed output.

The tests give each checker query 10 s of wall-clock time, a limit measured on an Apple M4 Pro. On a machine that is slower per core, a case can come back undecided. `INVARGENT_CHECK_TIMEOUT_MS=60000 dune test` runs the tests with the limit CI uses.

Each constructor name may be declared only once per program or signature, across all datatypes and both declaration forms (`datacons` and `type T +=`). The built-ins already declare `True`, `False` and `Tuple`. The duplicate check ignores constructors inside an `external type` string. Give them distinct names unless they implement the corresponding InvarGenT constructors. The OCaml exporter reads variant declarations in these strings to avoid reusing their names for existential wrappers such as `Ex1` and phantom constructors such as `Void_phantom`. When an `external type` can shadow an InvarGenT datatype, generated constructor expressions and unanchored patterns carry type annotations to keep their inferred owner, while embedded OCaml strings stay under OCaml's scope where a clash can still change which constructor OCaml selects. The exporter protects OCaml's own names in the same way: it writes `(true : Stdlib.Bool.t)` and `(() : Stdlib.Unit.t)` where an `external type` declares such a constructor, `Stdlib.Unit.t` where the program declares a type `Unit`, and `Stdlib.failwith` where it binds a value `failwith`.

Each type name may be declared at most once per program or signature, across `datatype`, `type T = ..` and `external type`. The fixed built-in types (`Tuple`, `Num`, `Integer`, `Int`, `Float`, `Bytes`, `Char`, `Bool` and `String`) cannot be declared. `Int`, `Float`, `Bytes`, `Char`, `Bool` and `String` take no argument. `Array` may be declared once with `datatype` or `type Array = ..` to give its index sorts, but not with `external type`. A user constructor cannot have a built-in result type, including `Array`. A constructor declaration may still precede its `datatype`. A program must declare every other type that it uses, before or after the use. For a type of OCaml, use `external type`, as in `external type List : type = "'a Stdlib.List.t"`.

A `datatype` can state a constraint that all its values satisfy, once instead of in every constructor: `datatype List : ∀a, n [0 ≤ n]. List (a, n)`, or `type List = .. : ∀a, n [0 ≤ n]. List (a, n)`. The invariant abbreviates constraints of the constructors. Each constructor gets it for every field whose type is that same datatype and for its result, without the parts that its other constraints imply. So `datacons LCons : ∀a, n. a * List (a, n) ⟶ List (a, n + 1)` gets `0 ≤ n`, and the `.gadti` file shows it there. A call that breaks the invariant is reported at the constructor, with a note at the `datatype`, except for some equations between types. A function knows the invariant of an argument that it matches. See the manual's tutorial for an example, and `examples/avl_tree_invariant.gadt`.

Index variables beginning with `n k i j m l` range over the integers and those beginning with `x y z w` range over the rationals. Datatype declarations name the sort of each index, as in `datatype List : type * int`. Numeric terms are polynomials over index variables: `*` multiplies inside formulas and parenthesized type arguments, while keeping its role as argument separator at the top level of constructor declarations. An integer polynomial also fits a `num` index, and a constraint can relate variables of both sorts. A published type has a whole bound for a fractional one on integer variables, also where you write the fraction: `n ≤ 7/2` becomes `n ≤ 3`. A bound inside `min` or `max` keeps its fraction. The numeric solver works linearly in monomials and factored products. An equation like `n = k + 1` distributes through `n * m`. The solver does not multiply inequalities or generate nonlinear lemmas.

When expansion would exceed 4,096 monomials, a solver row can retain a product of individually expanded factors. For example, two sums of 65 distinct variables each take 130 terms in this form. The solver can cancel the same product across equations even when its factors change order or exchange a constant scale. A retained product can have at most 4,096 terms across its factors, counting nonzero constants and a monomial multiplier. Multiplying a sum that contains a retained product by another sum still exceeds the representation. Exact polynomial checks outside the row solver still have the expansion limit.

`Int` is OCaml's unindexed `int`. `Integer n` is an integer with index `n`. Literals, arithmetic and the operands of `<=` in a guard use `Integer`. `Num x` is indexed by a rational and exports to OCaml `float`. Programs obtain a value of this type from an external declaration, for instance `external let to_num : ∀n[-9007199254740992 ≤ n ∧ n ≤ 9007199254740992]. Integer n → Num n = "float_of_int"`. The bounds keep the conversion exact in IEEE binary64.

A definition may carry a written type scheme, as in `let rec f : ∀n[0 ≤ n]. Integer n → Bool = ...`. A written scheme is a contract: inference takes its precondition as a premise of the body, adds no atom to it, and neither equates nor instantiates its variables. The type of a toplevel definition, an `external` or a constructor binds every variable it names, listed after `∀` or not. A constructor's variable that its result type does not name is private, so each match opens it afresh. Putting `_` as a conjunct of the precondition (as in `∀n[_]. ...`, `∀n[0 ≤ n ∧ _]. ...`, or `∀[_]. ...` on a local helper over enclosing variables) marks the scheme flexible and lets inference add atoms and specialize variables. Declarations without a body (`external`, `datacons`, `type +=`) refuse `_`. The `.gadti`, `.ml`, and Horn outputs always use the solved scheme without `_`.

A toplevel pattern binding follows the same rule. Take `datacons A : ∀k[k = 0]. Integer k ⟶ T k` and a value `mk_zero_val` with scheme `∀k[k = 0]. T k`. The rigid binding `let A n : ∀k[k ≤ 0]. T k = mk_zero_val` is refused (missing `k = 0`); writing `let A n : ∀k[k ≤ 0 ∧ _]. T k = mk_zero_val` lets inference narrow the precondition to `k = 0` and infer `n : Integer 0`.

A local `let rec` takes a scheme in the same place: `let rec loop : ∀i[0 ≤ i]. Integer i → () = fun i -> ... in loop 0`. The local scheme generalizes only the variables its own `∀` lists. Any other variable in it is the variable of that name in the nearest enclosing written scheme of a `let rec` or a `let x` definition, so a loop's bound can be stated against the size of an outer array. A name that no enclosing written scheme binds is an error. A local `let` without `rec` takes no scheme: its binding is monomorphic, and a scheme would generalize it, which the typing rule for `let ... in` does not do. The `dsolve` and `gadt` rows of `bench/programs.tsv` carry no written scheme, toplevel or local.

`let rec` binds a value: a function, a constructor applied to values, or another variable. The constructor's arguments may mention the bound name, as in `let rec ones = C (1, ones)`. Evaluating the right-hand side may store the bound name in a constructor, but may not return it or look inside it, even through a local name: `let rec x = let y = x in y` is an error, since it would give `x` any type at all. A toplevel `let` generalizes its type only when it binds a value, and a toplevel call must have a type without variables. A value here is a variable, a literal, a function, a constructor applied to values, arithmetic on values, or a `let` or a `match` of values. The thesis's calculus writes recursion as `μx.v` for a value `v`. The restriction is also what keeps array bounds sound: a call such as `array_make 1 f` builds an array that can be updated, and generalizing its type would let one cell be written at one index and read at another.

Running `invargent` and the tests also needs the SMT solver [z3](https://github.com/Z3Prover/z3) on `PATH` (`brew install z3`, `apt-get install z3`). Before an interface, OCaml code or Horn clauses are written, an independent checker regenerates the typing constraint of the annotated program from the plain typing rules and sends each obligation to the solver. Integer indices are SMT `Int` and rational indices are `Real`. When a nonlinear obligation mentions a `num` variable, an `Unsat` answer over `Real` proves validity over the rationals, while a `Sat` answer or a residual `num` existential becomes undecided so irrational solutions cannot pass as rational witnesses or countermodels. One rule goes beyond them: a definition that fails is checked again assuming, for each argument of a datatype type, the bounds on its indices that every value of the datatype satisfies. The checker derives these bounds from the program's constructors itself. An obligation that fails, or that the solver cannot decide, rejects the program and names the branch. Where the search chose a type the program does not record, such as the parameters of a package or the hidden indices of a cyclic value at a use, inference exports its choice and the checker checks the obligation at that choice, without the quantifier. The checker proves the clauses it is given, so InvarGenT also compares the annotated program with the parsed source: a clause that inference lost, repeated or exchanged, or a declaration that it changed, ends the run with an internal error. `-no_check` turns the checker off, but not this comparison. Inference then also keeps a rational index where a constructor needs an integer, because it tries an integer only after the checker refutes the answer. `-check_solver` picks another solver, such as `cvc5 --incremental`. `-check_rlimit` sets the base resource limit per solver query (default 1000000). Z3 uses ten times this limit for plain queries, `default`, and `qsat`, and a hundred times for `qe`. With the same solver version and a resource limit alone, as with `-check_timeout 0`, queries give the same verdict across machines. `-check_timeout` sets a time limit in milliseconds for each solver query and a shared budget for diagnosis queries (default 10000). Under z3, each tactic of a quantified query's portfolio gets the full limit, so one query can take up to three times `-check_timeout`. An obligation that requires several queries (such as term-witness checks for order or lattice existentials) can take several times that. With `-check_timeout 0`, the solver's resource limit alone bounds each query, including diagnosis. `-check_log` writes a single SMT-LIB transcript with a `(reset)` at the start of each solver session. Each answer the solver gives follows its command as a comment line, such as `; -> unsat`, so two runs can be compared answer by answer. A solver error is logged as `; diagnostic: (error ...)`, since it can come from an earlier command. Run `z3 -smt2 file.smt2` to replay a z3 log through EOF.

By default, `invargent foo.gadt` writes `foo.gadti` and `foo.ml` beside the input and compiles `foo.ml` with `ocamlc -c`. If `foo.ml` already exists, `invargent` leaves it untouched without verifying it unless `-overwrite_ml` is passed. If `ocamlc` rejects a generated `.ml`, `invargent` moves the failing file to `foo.ml.failed` for inspection and exits non-zero, so a rerun without `-overwrite_ml` regenerates and rechecks it. An export that compiles is then compared with its interface. Where OCaml gives a value a less general type, `invargent` tries a text with more annotations, and names the values that no text helps. The manual says which parts of a type are compared, under `-no_verif`. `-no_ml` skips OCaml export, and `-no_verif` skips compilation and comparison.

`-verify` and `-update` read an existing `foo.gadti` beside `foo.gadt` and apply its toplevel `val` schemes as rigid contracts; neither mode activates automatically. In `-verify`, every `val` entry in `foo.gadti` must match a toplevel definition in `foo.gadt` at a type no less general than the interface, or the run fails naming the missing atoms and leaves `foo.gadti` unchanged. In `-update`, a definition that fails against its interface annotation is retried without that annotation (leaving explicit source annotations intact) and `foo.gadti` is regenerated atomically. The definitions before it are inferred again only if they can have used the annotation. If the new `foo.gadti` could not be read back, only the `val`s at fault are dropped. If inference then fails, `-update` tries again without the `val`s that it had refused before, and at last without any. An interface may leave out any declaration of its program: it then uses the program's types, orders and lattices. A `datatype`, `external type`, `datacons`, `external`, `order` or `lattice` that it does declare must be the program's, up to the names of variables. Otherwise `-verify` refuses it and names both places, and `-update` reports the difference and writes the program's declaration. `-update` also reports each contract that it drops, unless the new file has the same type. The manual has the full rule, in the section on the command line. Passing `-verify` with `-update`, or `-update` with `-no_sig` or `-show_extypes`, is refused.

A program that needs search options can state them itself. Its first item is then a line that spells them as the command line does:

```
#options -term_abduction_timeout 3000 -num_abduction_rotations 4
```

Only comments may come before the item, and it takes the rest of its line, so no comment can follow it there. The options act as if they stood on the command line before the ones given there, so the command line wins. In one case it wins by a rule of its own: `-not_annotating_fun` on the command line cancels a `-full_annot` of the source, though `-full_annot` prevails when both are on the command line. A switch such as `-prefer_guess` has no opposite, but `-no_source_options` makes `invargent` ignore the whole item. The item may hold the options that tune the search, and those that annotate the exported OCaml, such as `-full_annot`. Every other option is refused at its place: a source that someone sends you cannot weaken the check, allow dead code, name a file or a command, or choose what a run writes or prints. The two lists are `source_options_allowed` and `command_line_only` in `src/InvarGenT.ml`. The generated `.gadti` and `.ml` do not mention the options, because an interface states types and not how they were found. `-verify` and `-update` infer again, so they take the options from `foo.gadt` as every run does. `-auto` starts its schedule from them. The settings that `-auto` prints can be added to the item.

## Typed holes

A `?` in place of an expression is a typed hole. `invargent` types it at whatever type its context demands, as it types `assert false`, and then prints a report for each hole instead of writing any file.

What a `?` asks for depends on where it stands:

- In place of an expression, it asks [what can stand there](#expression-holes).
- `match e with ?`, `ematch e with ?`, `function ?` and `efunction ?` ask for a [case split](#case-splits).
- `?[name]` as the body of an arm asks for a [nested case split](#nested-case-splits) on a binder of the arm's pattern.
- `if ? then`, `eif ? then` and `| pat when ? ->` ask for a [guard](#guard-holes). A parenthesised `if (?) then` or `when (?) ->` is an ordinary Boolean expression hole, and `when ? <= 10` remains an ordinary operand hole.

Named holes (`?x`) are reserved.

`-holes_json` prints the reports as one JSON document on standard output, keyed by each hole's source range.

A program with a hole, split, or guard hole is never checked or exported: the checker and the OCaml export each refuse it on their own. The run exits with status 1, or with status 2 when inference also fails.

A hole in a clause with an or-pattern has one report if the report is the same for every alternative. Otherwise each report names its alternative in a note, and under `-holes_json` in the field `alternatives`: for each alternative that the report is for, the source ranges of the sides taken. An edit applies to all alternatives, so it is withheld if they call for different ones.

### Expression holes

A report gives:

- the hole's goal type;
- the facts that hold on entry: the written precondition, the facts of the enclosing patterns, the comparisons of the guards that passed, and what the enclosing `let`s bound;
- the requirements on the hole's value;
- the type of each variable in scope.

For example, take `bad : ∀m, n, k[k=max (m, n)]. Integer m → Integer n → Integer k` with the body `fun a b -> if b <= a then ? else ?`. The first hole's goal is `Integer k` given `k=max (m, n) ∧ n ≤ m`, and the second's is the same given `m + 1 ≤ n`. The report uses the inferred scheme's names.

Some requirements come from the constructor or call whose argument the hole is. The rest of the definition places others, such as an `assert num` on the hole's value, what a later call of a local `let rec` does with it, or what the body of a local function asserts of an argument that the hole's value becomes. A requirement that one call of a function places on its result is stated for the hole as a whole.

A hole in code that typing skips is reported as unreached. An example is the code after a `let` over `assert false`, in an arm that never runs.

#### Requirements on an index that callers choose

The callers of a definition can choose an index, because its signature is written with variables or a constructor pattern opens one. The report then states the requirements only if it can prove that, whatever index the callers choose, some value for the hole meets them all. Otherwise the hole is reported as unavailable.

In `let f : ∀n. Integer n → Bool = fun u -> let p = ? in assert num p <= u; True`, the hole must be at most the index of `u`. Such a value always exists, so the report has `requires: k ≤ n`. With `assert num 2 * p <= u; assert num u <= 2 * p` instead, no value works when that index is odd, so the hole gets no report.

#### Conditional requirements

A requirement can also hold only on some inputs. In `fun u -> (fun x -> match u with y when u <= 10 -> positive x | _ -> True) ?`, where `positive` takes an `Integer n` with `0 ≤ n`, the hole must be nonnegative only when `u` is at most 10. The report then has the line `conditionally requires: n ≤ 10 ⟹ 0 ≤ k`, where `n` is the index of `u` and `k` that of the hole, and `10 + -1 * u` fills the hole.

The same holds after a `let` that opens an existential type which can be empty. With `root : ∀n. Integer n → ∃k[0 ≤ k ∧ k ≤ n]. Integer k`, a negative argument gives no result, so what follows `let a = root u in` can only fail where `0 ≤ n`. In `fun u -> (fun x -> let a = root u in positive x) ?` the report has `conditionally requires: 0 ≤ n ⟹ 0 ≤ k`. If the program asks for `0 ≤ n` before the `let`, the requirement needs no condition. Where the condition cannot be stated exactly, the hole gets no report.

#### Requirements on the caller's index

A requirement can name only indices that the callers choose. In `fun u -> (fun x -> positive u) ?` the hole can have any type, but the report has `requires: 0 ≤ n`, where `n` is the index of `u`. A filling can break this requirement by asking for the opposite: inference refuses `let _ = positive (-1 + -1 * u) in 0`, which needs a negative `u`.

Such a requirement can be conditional. In `fun u v -> (fun x -> let a = root v in positive u) ?` the hole can have any type, and the report has `conditionally requires: 0 ≤ n ⟹ 0 ≤ k`, where `k` is the index of `u` and `n` that of `v`.

A requirement on the value of an opened package has to hold for every value that the package can have, and the report states what that asks of the other indices. With the `root` above, `fun u -> (fun x -> let a = root u in positive (-1 * a)) ?` has `requires: n ≤ 0`, because `a` can be as large as `u`. A guard on the value counts too: `let a = root u in match a with w when 1 <= a -> positive v | _ -> True` asks for a nonnegative `v` only where `u` is at least 1. With `upz : ∀n. Integer n → ∃k[k = max (n, 0)]. Integer k`, `fun u -> (fun x -> let a = upz u in below a 3) ?` has `requires: n ≤ 3`.

The same holds for a package that is opened before the hole, although a filling can use its value. In `fun u -> let c = root u in (fun x -> let _ = below c 3 in 0) ?` the hole can have any type, and the report has `requires: n ≤ 3`. Where the requirement also names the hole's own index, as in `below c x`, the report keeps the index of `c`, because `c` itself may be what fits. It also keeps that index in `let c = root u in let y = ? in below c 3`, where the filling can return a package that has a value only for some values of `c`.

The condition can be a type that an arm fixes. In `fun u w -> (fun x -> match w with TBool -> positive u | TInt -> True) ?`, where `TBool` has the type `Tag Bool` and `w` the type `Tag a`, the report has `conditionally requires: a = Bool ⟹ 0 ≤ n`.

The conclusion can be a type too. In `fun v g -> (fun x -> match g with Zero -> (let _ = Two (x, v) in 0) | One -> 0) ?`, where `Zero` has the type `Gate 0` and `One` the type `Gate 1`, the hole must have the type of `v` only where the index `n` of `g` is 0. The report shows `v : a` and `goal: b`, with `conditionally requires: 0 = n ⟹ b = a`. So `v` fits, and so does `g`, with which `f` has the type `∀n. Gate 0 → Gate n → Integer 0`. The same holds for two variables in scope whose types only some arms equate.

If the arm for `One` needs the type of `v` as well, every input has an arm that needs it. The goal is then `a`, without a condition. With a third constructor `Other : Gate 2` the report keeps a condition for each arm, since the type of the hole can differ from that of `v` at 2. It also keeps the conditions where the arms fix types as well as indices. A goal without a condition can still exclude a filling that inference accepts. With `Square : ∀n. Gate n ⟶ Product (n * n)`, the filling `Square g` fits for a `v` of the type `Product n`, because `n * n` is `n` for both gates.

Meeting such a condition is not always enough, so every report with one has two notes, in one line:

```
  note: types that a conditional requirement equates at one index have the same constructors at all; a filling can meet everything listed here and still make a match arm unreachable
```

- No requirement can say that two types have the same constructors. In `fun g v -> match g with Zero -> ? | One -> v`, the report has `given: 0 = n`, `goal: b` and `conditionally requires: 1 = n ⟹ b = a`. The filling `g` fits, but `Two (v, v)` does not, although the premise is false wherever the hole is evaluated.
- A filling can fix an index so that no premise holds. In the first program, `let _ = Two (g, One) in let _ = Two (v, One) in Zero` does so, and then the arm for `Zero` is [unreachable](#arms-that-a-filling-makes-unreachable).

When a `let` binds the hole, the report also has what the body of the `let` asks of the caller's indices. In `fun u -> let y = ? in positive u` it has `requires: 0 ≤ n`. This must hold wherever the hole has a value, and a filling can see to that in two ways. It can leave the callers to provide a nonnegative `u`, as `0` does. Or it can return a package that has a value only for such a `u`: the filling `root u` fits, and the definition then takes every integer.

The body of the `let` can also ask through a pattern or a local function. `fun u -> let y = ? in let (a, b) = (0, u) in positive b` and `fun u -> let y = ? in let rec g = fun w -> positive u in 0` both have `requires: 0 ≤ n`. A requirement can relate two indices as well: where the program needs `2 * u` and `3 * v` to be the same integer, the report has `requires: 3 n = 2 i`, with `i` the index of `u` and `n` that of `v`.

With several holes in a definition, a report states a requirement only if no filling of another hole removes it. In `fun u -> (fun x -> let b = ? in positive u) ?`, the first hole can return a package. The filling `root u` has a value only for a nonnegative `u`, so `positive u` then asks nothing of the callers, and the definition takes every integer. The report of the second hole therefore leaves `0 ≤ n` out, and says that something is missing:

```
  goal: any type
  note: the definition can ask more of its inputs than is listed here
```

The report of the first hole still has `requires: 0 ≤ n`, which must hold wherever that hole has a value. The same goes for a hole that stands beneath the `let` of another. In `fun u -> let a = ? in let b = ? in positive u`, the second hole has `requires: 0 ≤ n` and the first has the note.

The goal is read in the same way. In `fun u -> (fun x -> let b = ? in let _ = Two (x, 0) in 0) ?`, where `Two` takes two values of one type, a filling of the first hole can keep `Two (x, 0)` from being reached. The second hole then admits every integer, so its report has `goal: Integer n` and the note. With `let _ = Two (x, 0)` before `let b = ?`, the goal is `Integer 0`.

Only a `let` can remove a requirement in this way, and only from what follows it. In `fun u -> (fun x -> let _ = positive u in let b = ? in below 3 u) ?`, the second hole keeps `requires: 0 ≤ n`, and `3 ≤ n` is left out. The compiler considers only the packages that the program itself declares, not one that a filling could declare. If none of them can be empty, the reports keep every requirement.

Under `-holes_json`, conditional requirements are listed in `conditional_requires`, each with a `premise` and a `conclusion`, and never in `requires`. The field is absent when there are none.

An arm `assert false` must not run. So in `fun u -> (fun x -> match u with y when x <= 0 -> assert false | _ -> 1) ?` the report has `requires: 1 ≤ n`, where `n` is the index of the hole. With `u <= 3` in place of `x <= 0`, the report has `requires: 4 ≤ n`, where `n` is the index of `u`. When the known facts leave more than one comparison of the arm's condition open, the hole gets no report if one of them names its index, and otherwise the report leaves the requirement out.

#### Requirements that a report cannot state

A definition can ask something of its inputs that no line of the report can state. In `fun u v -> let y = ? in let a = upz u in match a with w when 2 <= a -> positive v | _ -> True`, the condition is on the greater of `u` and 0. The goal and the variables in scope are right, and the report has this line after the requirements:

```
  note: the definition can ask more of its inputs than is listed here
```

The filling `0` fits, and it gives `f` the type `∀k, n[0 ≤ n]. Integer k → Integer n → Bool`, so callers have to provide a nonnegative `v`. The compiler does not look for what is left out when the hole is a guard.

#### A use that the compiler cannot follow

To find what later code asks of the hole, the compiler follows the hole's value through the definition. It can lose the value in a call or a choice. In `fun u -> let h = ? in let g = fun b -> b h in let _ = g (fun x -> positive x) in 0`, it does not see which function takes `h`. The constraint that inference solves still has the requirement, and the report takes it from there: the goal is `Integer n`, with `requires: 0 ≤ n`.

Such a report has to state everything that the definition asks. In `fun u -> let h = ? in let _ = positive h in positive u` it has `requires: 0 ≤ n ∧ 0 ≤ k`, where `n` is the index of `u` and `k` that of the hole. If the compiler finds something that the report would leave out, or cannot tell, the hole is reported as unavailable. These are the usual causes:

- The definition has another hole.
- An equation between two inputs is asked only under a condition.
- A `let` opens a package whose contents inference has to find, such as the result of an `ematch` or of a local `efunction`.
- The hole's index is fixed only under a condition. In `let rec h = ? in match u with y when u <= 1 -> (let _ = Two (h, u) in 0) | _ -> 0`, `h` has the index of `u` only where `u` is at most 1.
- The hole is a split on a value whose index inference finds.

#### An index that inference picks

Inference can also settle on an index only because the hole is open. In `fun u -> (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?`, where `below` takes an `Integer m` and an `Integer n` with `m ≤ n`, it settles on 3 for the hole. But `0` fits too, so the hole gets no report.

The index of a variable in scope can be such a choice too, and then the report shows a variable in its place. In `fun u w -> (fun x -> match w with TBool -> (match u with y when u <= 9 -> below u 3 | _ -> True) | TInt -> (match u with y when u <= 9 -> positive u | _ -> True)) ?`, inference gives `u` the type `Integer 0`. The report has `u : Integer n`, with what each arm asks of `n`:

```
  conditionally requires: a = Bool ∧ n ≤ 9 ⟹ n ≤ 3
  conditionally requires: a = Int ∧ n ≤ 9 ⟹ 0 ≤ n
```

So `let _ = positive (u + -1) in 0` fits, and callers can then pass 1 to 3. Where the report cannot state what the program asks of the index, it has the [note](#requirements-that-a-report-cannot-state). A number that the program does fix stays, as in `let u = 0 in ?`, or where every arm of a match gives it. The type of the definition itself, in the first line of the report, is the one that inference found with the hole open, picked numbers included. So are the types in the report of a guard hole.

#### The result of a recursive call

A recursive call runs the body again, so its result can have another index than the hole. In `let rec g = fun u -> let a = g True in let _ = a + 1 in ?`, the report has `a : Integer n` and the goal `Integer k`, and the filling `a + 1` fits.

A recursive call with another argument can say nothing of the hole that a goal could state. In `let rec g = fun k -> let _ = positive (g 0) in ?`, only the result of `g 0` cannot be negative. The filling `k` makes that result `0`, although `k` itself can be negative. Such a hole is reported as unavailable. The report stays where the changed argument cannot change what the call requires, as in `let rec g = fun u -> let _ = positive (g True) in ?`: no integer comes from a Boolean.

The call can also change the parameter of a function inside the result. In `let rec g = fun u -> let _ = demand (g True) in ((fun k -> ?), True)`, where `demand` takes a pair of an `Integer 0 → Integer 0` and a Boolean, the filling `k` fits, so this hole is unavailable too.

#### The result of a local function

A local `let rec` can be used at several types, so the rule for another argument also holds for a call from outside its body. In `let f = fun u -> let rec g = fun k -> ? in let _ = g 0 + 1 in 0`, only the result of `g 0` has to be an integer. The filling `k` fits, and `g True` could then give a Boolean, so the hole is unavailable. The same holds when a name for `g` makes the call, as in `let rec a = g in a 0 + 1`.

The report stays in three cases:

- The argument has nothing of the type that the call asks for. With `g True + 1`, the goal is `Integer n`.
- The call leaves the type or the index of the result free. With `? + 1` as the body of `g`, any integer fits, whatever `g 0` is.
- The function has one type for all its calls, as `let g = fun k -> ?` without `rec` does. Then `k` is an `Integer 0`.

Two calls can also need one type at the hole. With `Any ?` as the body of `g`, where `Any` takes an `Integer n` to a `Plain n`, `Two (g 0, g 1)` admits `0` but not `k`. The compiler follows each chain of calls from the hole. When two chains give the hole's type a common variable and one of them changes an argument, the hole is unavailable. The rule does not compare the arguments of different chains. So with `let rec a = g`, the hole is unavailable for `Two (a 0, g 0)` too, although `k` fits. The same goes for a loop that calls itself with its own argument, `let rec loop = fun x -> match u with True -> loop x | False -> g x`.

A chain ends where a recursive call would repeat it. After 64 steps the compiler stops following calls. A call that it has not followed can ask for anything, so the hole is then unavailable. Only a hole of any type can keep its report, because the check in [Holes of any type](#holes-of-any-type) reads all the calls.

The rule looks at the types of the arguments and not at whether a filling can use them. So `let rec g = fun _ -> ? in g 0 + 1` has no report either, although no filling can name the argument. Nor does `fun b -> b ?` when a call passes it a function on integers, although `b` gives no value of the hole's type.

#### Arms that a filling makes unreachable

Every arm other than an `assert false` must be reachable for some input. In `let p = ? in let m = function y when p <= 3 -> True | _ -> False in 0`, a hole filled with `4` makes the first arm unreachable, and inference then rejects the program. The goal `Integer n` and the variables in scope are right, but the report does not say which values keep an arm reachable. It therefore has this line after the requirements:

```
  note: a filling can meet everything listed here and still make a match arm unreachable
```

Under `-holes_json`, the field `incomplete` holds the text of the note, both in the hole's object and in each open arm of a split. The note on [what a report cannot state](#requirements-that-a-report-cannot-state) is in this field too, and a semicolon separates the two when a report has both. The field is absent when there is no note. A tool that reads `requires` and `conditional_requires` as everything that a filling must meet should check this field first.

With `when p <= y` instead, every value of the hole leaves some `y` for each arm, and the report has no note.

The hole's value can depend on the variables in its scope. In `fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?`, the filling `u + 1` makes the first arm unreachable, so that report has the note too.

An arm can also need a type that the goal does not show. In `fun u -> (fun x -> match u with TBool -> (let _ = Two (x, True) in 0) | _ -> 0) ?`, where `TBool` has the type `Tag Bool` and `Two` takes two values of one type, only a Boolean in the hole keeps the first arm reachable. Such a hole is reported as unavailable.

So is a hole in an arm whose pattern fixes a type that nothing else determines. In `fun x -> let m = fun s -> (match s with TBool -> (let _ = Two (x, ?) in 0) | TInt -> 0) in 0`, the goal would be the type of `x`. But `True` fits too: nothing uses `m`, so inference can give `s` the type `Tag a` where `x` has the type `a`. With `let rec m`, whose type is general, or with a signature that says what `s` is, the hole has its report.

A hole outside the match can have either of two types as well. Take `f : ∀a. a → Tag a → Bool` and its definition `fun u s -> (fun x -> match s with TBool -> (let _ = Two (x, u) in True) | TInt -> True) ?`. Both `True` and `u` fit, because `u` is a boolean in the only arm that uses `x`. The hole is unavailable. If the second arm had `Two (x, u)` too, only `u` would fit, and the report would say so.

With `-allow_dead_code`, the check is off and no report has the note. The note on constructors stays.

#### Holes of any type

A hole that nothing constrains has any type, and then the types of the variables in its scope fit too. In `fun u -> let rec g = fun k -> (fun z -> ?) in Two (g 1, g True)`, where `Two` takes two values of one type, `0` fills the hole but `k` does not, since it is an integer in one call and a boolean in the other. In `Two (g 1, g 2)`, `k` does not fit either, since its type has a different index in each call. The report therefore says that the hole is unavailable.

A call can also ask something through the definition that it calls. In `fun u -> let rec h = fun k -> ? in let rec m = fun x -> positive x in let _ = m u in Two (h u, h minus)`, where `minus` is -1, the filling `k` needs `u` to be -1, and `m u` needs it to be nonnegative. The value of an opened package can be any that the package allows. So `k` does not fit in `fun b -> let rec h = fun k -> ? in match b with Packed u -> Two (h u, h 0)`, where `Packed` holds an integer with an unknown index: the filling would need every such integer to be 0. Both holes are unavailable.

Inference refuses an arm that no value can reach, so a filling must not make an arm unreachable, even in a function that nothing calls. In `fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match u with y when 0 <= u -> 0 | _ -> 0) in Two (h 0, h (u + 1))`, the filling `k` needs `u` to be -1, and then no value passes the guard. This hole is unavailable too.

The report says which types the typing rules allow in the hole. Inference can refuse such a filling when its search does not find the type of the whole definition. In `fun v -> let rec h = fun k -> ? in let c = root v in Two (h c, h 0)`, the filling `k` fits where `v` is at most 0, so the hole has any type. But inference accepts `k` only if the definition has a written type that says `n ≤ 0` for the index `n` of `v`.

The check can also withhold a right report. In `fun u -> let rec h = fun k -> ? in let _ = (match signed u with Natural c -> 0 | Negative -> 0) in Two (h 0, h (u + 1))`, where `signed u` has the index of `u`, `k` makes `u` -1, and no value of `signed u` reaches the arm for `Natural`. Inference still accepts `k`, since it can make the match a function that takes any index. The check does not rely on that, and the hole is unavailable.

To decide this, `invargent` tries fillings built from the scope. Where the check cannot tell, the report stays "any type". This is so where two patterns give one type different shapes that contain type variables, such as `(a, b)` and `a → b`. If the compiler has also [stopped following calls](#the-result-of-a-local-function), the hole is unavailable.

The types of the fillings can grow exponentially, as when `fun t -> g (g t)` is itself composed in the same way a few times over. As it tries the fillings for one hole, the check walks at most a million type constructors and variables. Past that, it reports the hole as unavailable. If it gets there only when it compares the indices, after every filling has fitted without them, the report stays "any type". The count leaves out two kinds of copies: the types of the variables in scope, which the check copies once beforehand, and the types at the calls, which it copies once in each of its passes over the definition.

### Case splits

`match e with ?` and `ematch e with ?` ask for a case split on `e`, and `function ?` and `efunction ?` ask for the same split on the function's argument type. The input type must be a complete algebraic datatype, `Bool` or a tuple. The report then lists one arm per constructor in declaration order. It marks an arm `assert false` when its constructor premises contradict the facts in scope, and gives each reachable arm its own hole report.

For example, `let height : ∀a, n. Avl (a, n) → Integer n = function ?` splits `Avl (a, n)` into an `Empty` arm with height zero and a `Node` arm whose fourth field carries the required height.

The split and its arms state what the rest of the definition places on the value, as the report of an expression hole does, and an arm's facts can settle a conditional requirement.

#### Names of the pattern binders

Each open arm names its pattern binders from the resolved outer type of each field, appending `_1`, `_2`, ... per stem in field order. For `Avl (a, n)` this suggests `Node (avl_1, x_1, avl_2, integer_1)`, and a pair of Booleans gives `(bool_1, bool_2)`. Polymorphic payloads and unknown or existential fields fall back to `x_1`, `x_2`, and so on. Names already in scope are skipped, so an outer `avl_1` shifts the subtrees to `avl_2` and `avl_3`.

#### Applying a split

Under `-holes_json`, the split also carries one parenthesised replacement over the whole `match`/`ematch`/`function`/`efunction` span. Applying it writes the arms out, with a `?` in each open one, and the next run reports on each `?` as a hole of its own.

#### A split whose requirement is unavailable

When the requirement of the split is unavailable, the report still lists the arms: they depend on the type of the scrutinee and on the facts in scope, and not on what the hole must be. Each open arm then has the split's reason in place of its goal, and the split and its arms show the facts and variables in scope without any requirement.

The facts are those of inference with the hole open, and a filling can change what inference chose. So such a split marks an arm `assert false` only when the type of the scrutinee, a written precondition, an enclosing pattern or a guard excludes it. An inferred precondition does not count, and where inference chose a value for one of the indices involved, every arm is listed open. An arm that the chosen value contradicts then has `_` for its fields and shows no facts.

After such a split is applied, the goals of the new holes are usually unavailable too, because the rest of the definition still uses the result in the same way. They become ordinary holes to fill by hand, and inference then checks the filled program. Inference can also give up on the definition while one of these holes is open, which leaves it unsolved, and still accept it once the hole is filled.

### Nested case splits

Writing `?[name]` as the entire body of a `match`, `ematch`, `function`, or `efunction` arm asks for a nested case split on one binder `name` of that arm's pattern, as in `| Node (left, x, r, h) -> ?[left]`. The selection is checked lexically against the pattern: `name` must occur beneath a constructor or tuple, and not on the right-hand side of `as`. The pattern can have no `|`.

The split uses the facts of the outer pattern and of the `when` guards to refute impossible inner constructors, and leaves inconclusive arms open. It keeps `name` bound as `(<pat> as name)`, alongside the sibling bindings and the surrounding alternatives.

Under `-holes_json`, the edit replaces only that arm, without its leading `|`. It preserves any completed `when` guards in order across every expanded arm. The edit is withheld in five cases:

- a `when` guard contains a hole, as in `when ? <= h` or `when (?)`;
- the field's type depends on a sibling pattern refinement that cannot satisfy the pattern-typing rules without a nested `match`;
- the field type cannot be split;
- the field is a record, and its pattern would be read as one of another record type with these fields, because only inference knows the type. A split of a whole `match` is withheld for this reason too;
- the arm span holds non-UTF-8 bytes.

`when ? -> ?[name]` behaves like `when ? -> match name with ?`.

### Guard holes

Writing a bare `?` in guard position (`if ? then e1 else e2`, `eif ? then e1 else e2`, or `| pat when ? -> e`) asks for a guard condition. Inference abduces a conjunction of integer comparisons over the indices carried by local bindings so that the guarded branch checks. For `if ?` and `eif ?` it then reports whether the `else` branch checks under the guard's negation. A guard hole gets no report when a [conditional requirement](#conditional-requirements) concerns anything but the caller's indices. One on those indices alone is left out of the report, because the comparison that a report suggests asks nothing new of them. A guard that you write yourself can still break it, through the precondition of a function that it calls.

In the examples below, `need_pos` takes an `Integer k` with `1 ≤ k`, and `positive` takes an `Integer n` with `0 ≤ n`.

`bench/guard_holes.py` evaluates guard-hole edits across the benchmark suite (see [Guard holes](bench/README.md#guard-holes)).

#### A comparison to put in place of the hole

The report suggests replacing `?` with a comparison, in both text output and `-holes_json`, under these conditions:

- One comparison suffices, and any explicit `else` branch checks.
- An inferred result of the guarded local meets what the enclosing definition requires of it: each `assert num`, the precondition of each function or constructor that takes it, and each written type.
- The search finds one result for both branches of an `if` that meets such requirements.
- No written type of the definition already fails with the hole open.
- Each index operand is either directly bound as an `Integer` variable in scope (preferred) or exposed by a unique, precondition-justified call to a pure exhaustive projection in scope, such as `height l`. Ambiguous, uncertified or unjustified calls withhold the edit but keep the report of what carries each index.
- Inference has typed the definition again with the comparison in place of `?`.
- The comparison takes no assertion goals away. Inference uses these goals to prove that a guarded `assert false` arm cannot run, and arithmetic anywhere in a program turns them off in every definition. So in a program that contains an `assert false`, the comparison must not bring the first arithmetic, unless `-disable guard_erasure` or `-force_no_dead_code` has already turned the goals off.

If the second inference refuses, or assertion goals would be lost, the report still shows the comparison, but withholds the edit and gives the reason. In `match (if ? then (need_pos x; 4) else 4) with y when y <= 3 -> () | _ -> ()`, for instance, where `x` is an integer, `1 <= x` makes the branch check, but the first arm can never run.

#### A comparison that a branch proposes

Inference first types the program without its guarded branches, and the search keeps the types found there. When the branch does not check at those types, another choice of types might still work, so the report is undecided unless a branch proposes a guard that inference accepts.

A branch proposes the comparison that it asks for by itself, whatever the enclosing inferred definitions ask of it: the guarded branch proposes what it needs, and the `else` branch the opposite of what it needs. In `let rec g k m = if ? then (need_pos k; g (k - 1) m + 1) else k + m`, for instance, the guarded branch asks for `1 <= k`. When a branch calls a function that it defines itself, the call asks for what the body of the function asks of its argument, so the branch `(let rec h j = need_pos j in h k)` asks for `1 <= k` too. Such a body's calls to its own function are ignored. A branch proposes nothing if following the calls takes more than 64 copies of the bodies.

The report suggests such a comparison under three conditions, besides the one on assertion goals above:

1. Inference types the definition with it, in a tenth of the steps that `-num_abduction_timeout` allows.
2. An inferred definition places no new bound or equation on the indices of its arguments. In `let f x y = let rec h z = need_pos z in if ? then (need_pos x; h y) else ()`, the guard `1 <= x` would leave every caller of `f` to prove `1 ≤ y`, so the report stays undecided.
3. Inference also types the later toplevel definitions that use this one, because the guard may still give an argument a narrower type. In `let f k = if ? then need_pos k else ()`, it makes `k` an integer. After a later `let g () = f True`, the report on `f` stays undecided.

The branches of an `eif ?` without a written result type do not say what the `eif` returns, so only inference can test the comparison that the report shows. The report suggests that comparison under the same three conditions. In `let y = eif ? then (need_pos x; x) else 0 in ()`, it suggests `1 <= x`. When inference refuses it, the report withholds the edit and gives the reason.

So an offered comparison promises three things: the definition types, the later definitions that use it type, and no definition loses an assertion goal. No other setting of the whole program depends on a comparison.

A branch proposes nothing if it asks for several comparisons, if a branch contains a hole, or if the definition has another guard hole. In the last two cases, the report on an unwritten `eif ?` withholds the edit too.

#### No guard needed

When the guarded branch checks as it stands, the report can say that no guard is needed, unless the branches of an `if` give different results or make a local loop's recursive calls disagree on the result they share.

The report says so only after inference has typed the definition again with a guard that tells it nothing. An inferred type must then ask no more of the indices of the arguments than with the hole open. If inference refuses, the report is undecided and quotes the reason. In `assert num (if ? then 4 else 4) <= 3`, for instance, the branches agree but the assertion fails. Where the branches agree on their own, a requirement of the `else` branch alone, such as a callee's precondition, is left to that second inference. Inference can spend minutes on such a definition without an answer, so it stops there after a million numeric charges, the units that `-num_search_rows` counts, and the reason says so.

A definition that asks more of its arguments may still need a guard to accept them all. In `let f x = let rec g k = if ? then k else (need_pos k; k) in g x`, the branches agree, but without a guard `f` takes only positive integers. The report offers `k <= 0`, which the `else` branch [proposes](#a-comparison-that-a-branch-proposes) and which lets `f` take every integer. When no branch proposes such a guard, the report is undecided, even where no guard would help. In `let f x = let rec g k = if ? then g (k - 1) else 0 in assert num x <= (g x); ()`, the assertion asks for `x <= 0` whatever the guard. The report is undecided too when the comparison of the two types is inconclusive.

In each of these cases the report shows both types, so that you can see which arguments need a guard. For the first `f` above it ends with:

```
  guard (if): i ≤ 0
    carried by: i in k : Integer i
    else branch: checks under negation
    suggest: k <= 0
    with the hole open: ∀a, b. b → a
    without a guard: ∀n[1 ≤ n]. Integer n → Integer n
```

The second type names the index of an argument as the report's list of variables does, here `x : Integer n`. Under `-holes_json`, the field `scheme_without_guard` of the guard holds the second type, and the field `scheme` of the hole holds the first. When the report has no such type, `scheme_without_guard` is absent.

The comparison of the branches can also leave the question open. It reads the branches at the types that inference finds without them, and it does not know what a recursive function that a branch defines returns. When the definition has no other hole, `invargent` then asks inference and the checker. The report says that no guard is needed if three things hold:

- the definition types with a guard that says nothing;
- its type asks no more of the indices of the arguments than with the hole open;
- the checker accepts the result.

The result of an `eif ?` without a written type is a package, and without a guard its postcondition can say less than another guard would let it say. So when the type of the definition has a package, the later toplevel definitions that use it must type as well. In `let f x = eif ? then x else x + 1`, no guard is needed. In `let f x = eif ? then x else 0`, none is needed either, unless a later definition passes the result to a function that takes only nonnegative integers. The report is then undecided, and `0 <= x` is a guard that would do.

The later definitions only have to type. One of them may still take fewer arguments than under another guard. In `let f x y = eif ? then x else y`, the report says that no guard is needed. After a later `let z = fun x -> let r = f x 0 in positive r`, `z` then takes only `Integer 0`, while `0 <= x` would let it take every nonnegative integer. The report does not mention this, because it cannot tell such a definition from one that asks the same under every guard.

The later definitions must type also when the package of such an `eif ?` never leaves the definition. With the hole open, inference does not see the arms, so it can give an argument a more general type than the arms allow. In `let f x = let _ = eif ? then x else x + 1 in ()`, the arms make `x` an integer. The report is undecided if a later definition calls `f True`.

For instance, `let f x y = if ? then x else y` needs no guard, and neither does `if ? then g (k - 1) + 1 else (let rec h j = j in h k)`. Inference stops here after 100,000 numeric charges. With `-no_check` it is not asked at all. The checker may also be unable to answer, for instance because `z3` is not on `PATH`. In these three cases the report does not say that no guard is needed. It still offers a comparison that a branch proposes and inference accepts. Without one it stays undecided. Its reason then names the limit or the checker's error, if one of these was the cause.

Inference may also accept a comparison that a branch [proposes](#a-comparison-that-a-branch-proposes) where no guard is needed. In `let f x = let rec g k = if ? then (let rec h j = need_pos j in h k) else () in ()`, the definition needs no guard, but without one `g` takes only positive integers. The report then gives both answers, without checking that the guard leaves less to the callers of `g`:

```
  guard (if): true (no guard needed)
    else branch: unreachable under negation
    a branch still proposes: 1 ≤ n
    carried by: n in k : Integer n
    suggest: 1 <= k
```

In the same way, `if ? then () else need_pos k` in the body of `g` is offered `k <= 0`.

Under `-holes_json`, the guard's `status` is then `no_guard_needed`, and `condition`, `carriers` and `replacement` hold the comparison.

Only indices are compared. With the hole open, the branches do not take part in inference, so an argument can turn out to be an `Integer`, and two arguments can turn out to share one type, as in `let f x y = if ? then x else y`. A later `f True 0` then fails, but it fails under every guard. With `(let rec h j = (need_pos j; j) in h y)` as the `else` branch, the definition types only for a positive argument, and the report stays undecided.

#### No guard found

The report says that no guard was found only when it can prove that none types the program. In `if ? then need_pos 0 else ()`, the call fails whatever the guard says.

In `let f x = let rec g k = if ? then k else k + 1 in g x`, the branches differ at every `k`, so the report says that no comparison of the indices in scope lets inference type the definition. With `if ? then g (k + 1) else k` as the body of `g`, no such comparison lets inference type the loop, and the report says so. An `eif` there can still infer an existential result, and an operand that asserts a bound of its own can still fix the result.

#### Undecided reports

The report is undecided where a guard might still fix the result. In `if ? then k else 0`, only a conjunction makes the branches agree. In `if ? then k else g (k + 1)`, the guard `5 <= k && k <= 5` does it.

The report is also undecided when only the recursive branch needs a guard to return what the `else` branch gives, as in `assert num 0 <= k; if ? then g (k - 1) + 1 else k + 1`. Where the recursive calls must first be given the `else` branch's result, a requirement of the `else` branch alone needs a guard too. In `if ? then g (k - 1) + 1 else (positive k; k + 1)`, the `else` branch proposes `k + 1 <= 0`.

An index left open by a call must be one index for all the inner branches that constrain it, as inference requires. With `external close : ∀i, j[i ≤ j ∧ j ≤ i]. Integer i → Integer j`, the branch `close (if x <= 0 then x else x - 1)` asks for two, so the report is undecided. The check tries the terms that the branches give, a constant, and all their bounds together, and can miss another index that would do.

The report is undecided too when the check cannot decide what the `else` branch gives. This can happen when the branches return an index and the `else` branch has a bound such as a callee's nonlinear one.

### What the reports do not promise

- The facts in a report are those of inference with the hole open, and a filling can change what inference chose.
- "Any type" promises nothing about the indices of a loop. In `fun u -> let rec h = fun i -> match u with True -> ? | False -> h (i + 1) in h 1`, `i` does not fit, because its index changes at the recursive call. The report is still "any type", since most fillings of a loop fit.
- "Any type" leaves out the value of a package that is opened around the hole, where the hole's value leaves the package. In `fun b -> match b with Packed u -> ?`, `0` fits and `u` does not.
- "Any type" leaves out what a filling asks of an index that inference could still choose. With `root` as [above](#requirements-on-the-callers-index), `k` fits in `fun v -> let rec h = fun k -> ? in let c = root v in let _ = Two (h c, h 0) in 0` only if `v` is at most 0. Inference does not find that condition and refuses `k`.
- "Any type" can leave out what a local definition asks of its inputs beyond its first 256 bounds, and what its arms ask beyond their first 256 bounds and equations.
- "Any type" leaves out variables of the hole's own type. In `let rec g = fun k -> let r = g k in ?`, the pair `(r, r)` does not fit.
- "Any type" rests on a test of fillings from the scope and not on a proof.
- When inference refuses a comparison, that does not show that the comparison is wrong, because inference can fail to find types that exist.
- The second inference that confirms a comparison covers this definition alone, with its other holes still open. It does not cover the other definitions. Only for a comparison that [a branch proposes](#a-comparison-that-a-branch-proposes) does it cover the later definitions that use this one.
- The checker does not run on a suggested edit.
- An offered comparison does not account for callers outside the program.

## Other options, tests and goals

To reproduce an annotated `.ml.target`, use `-full_annot -overwrite_ml` and
the inference options of that fixture's `test_case`. For example,
`only_guarded_arm` also needs `-allow_dead_code`. The comparison allows
differences in layout.

`-horn file.smt2` writes the typing constraint as constrained Horn clauses in SMT-LIB 2, for CHC solvers such as Spacer (`z3 fp.engine=spacer`). The clauses keep the type shapes of the inferred answer. Each inferred numeric constraint becomes an unknown predicate: the precondition of a definition and the constraint of an existential type. A type scheme given in the source, on a toplevel or a local definition, exports its solved scheme without becoming an unknown predicate: a rigid scheme keeps its admitted domain, and a flexible scheme with `_` uses its solved precondition. The file's header names each predicate and counts the clauses with an existential head, which ordinary CHC solvers do not accept. Integer-only nonlinear programs export with `; Arithmetic: nonlinear.` in the header; nonlinear rational programs are refused before writing a file so irrational models cannot enter the clauses. A CHC solver finds some solution, not the weakest one. So each definition that no later definition uses starts from the precondition InvarGenT inferred for it. `-horn_entry any` starts it from every input instead, and `-horn_entry none` gives it no start. `-horn_model model.smt2` checks a solver's solution, the `define-fun`s of its model, with the checker's solver. `-horn_check_answer` checks that InvarGenT's own answer solves the clauses, so the export asks no more than the problem InvarGenT solved. `-horn_int` writes, and checks solutions of, the integer reading of the clauses for solvers without reliable rational arithmetic, such as Eldarica. `bench/evaluate.py` runs all of this over the examples and tabulates the results (see `bench/README.md`).

The phase-driven search (`invargent_search`) solves invariants across the numeric, order, and lattice sorts.

The search falls back on proposal strategies and internal retries when its first attempt fails: retries in other modes, rewrites of the source, proposed typings of calls, guards for cyclic values, abduction-internal retries, and solver-iteration recovery passes. Item-level strategies run behind a single driver (`src/Proposer.ml`), with cyclic-value strategies in `src/Cycles.ml`. `-list_strategies` prints their names. `-disable name1,name2` switches the named strategies off, and so does `-disable cycles` for the seven cyclic-value strategies, or `-disable all`. `-no_cycles` switches off the `Cycles` plugin module altogether. A strategy that is off behaves as if it had no answer, so the search goes on to the next alternative. With nothing disabled the search is unchanged. `-reached` prints, on exit, the strategies the run consulted. `bench/evaluate.py --ablation` switches each strategy off in turn over the examples (see `bench/README.md`).

When the numeric search joins the branches of a definition, it solves one region for each choice of `min` and `max` arguments, and uses linear programming to drop the inequalities that others imply. `-reducer_counts` prints one line about this step to stderr on exit, summed over the run:

```
Pending-row reducer: regions=42 infeasible_stops=1 work=12828 out_of_fuel=0
```

`regions` counts the regions where the step examined some inequalities. `infeasible_stops` counts the times it found them contradictory. `work` is the pivot work charged: one unit for each row a pivot meets, including the pivot that a region's work limit refused. `out_of_fuel` counts the times a region's work limit cut the step short. The option does not change the search.

`-auto` turns on meta-automatic mode, which retries a failed whole-program inference over a fixed, ordered schedule of user-level settings overlaid on the command-line options: the caller's initial settings, `-same_with_assertions` (when the program carries `assert num` or `assert type`), `-prefer_bound_to_local -only_off_by_1`, `-prefer_bound_to_local`, `-prefer_guess`, `-iterations_timeout 24`, `-term_abduction_timeout 3000 -num_abduction_rotations 4`, and `-num_abduction_timeout 40`. Duplicate effective settings are skipped, higher user limits are preserved on budget-raising steps, and the first checked answer wins. Because different settings can change the inferred type, `-auto` is off by default and prints the winning settings (`InvarGenT: Auto settings: ...`), which can be passed directly to replay the run without `-auto`. With `-time`, each attempt also reports its wall time (`InvarGenT: Auto attempt ...`). `-auto_timeout` sets the per-attempt OCaml CPU time limit in seconds via `ITIMER_VIRTUAL` (default 60; 0 disables it); it does not bound external SMT solver time, which `-check_timeout` and `-check_rlimit` govern. Parse errors, typed holes, static errors, missing solvers, and undecided checker verdicts stop on the first attempt without retrying. Only the winning attempt writes `.gadti`, `.ml`, `-horn`, or `-check_log` output.

`-num_search_rows` caps the rows derived by one abduction projection, the rows derived (or, for linear cyclic replays, the rows checked and LP pivots) of one cyclic replay feasibility or implication check, the extremum arm choices materialized by an abduction `min`/`max` case split, or the branch combinations expanded by a pruning or disjunction-elimination `min`/`max` case split, at 8,192 by default. In disjunction elimination, each combination of extremum arms gets a fresh row limit. The projections of the branch and its premise share that limit. Running out ends that check without a verdict. `-num_abduction_candidates` allows 100,000 candidate generation, scoring and validation attempts in each first simple abduction search. `-num_abduction_timeout` still counts simple abduction steps and sets the separate retry pool. With `-trace`, a budget stop reports the check and its count.

`dune test` runs each test in a sandbox, a directory that holds only the files that the test's rule declares. A test that reads a new file therefore needs that file among the `deps` of its rule, in `src/dune`, `doc/dune` or `doc/icfp27/dune`. The rule of `Tests.exe` declares all of `examples/`. `dune exec` uses no sandbox, so only `dune test` shows that a declaration is missing. A new rule starts its `deps` with `(sandbox always preserve_file_kind)`. `src/CheckTestSandboxes.ml` fails `dune test` when a rule has no sandbox, or when a new `dune` file is not on its list in `src/dune`.

Dune keeps the result of a test until something that the test's rule declares changes. A test that reads a new environment variable therefore needs `(env_var NAME)` among those `deps`. `src/CheckTestVariables.ml` fails `dune test` when one is missing: it looks for the variables in the OCaml modules, Python scripts and cram tests of each rule and in the programs of this project that the rule runs. `src/VariableReads.mll` lists the forms that it knows, and the check refuses others.

The test executable takes ounit2's options after `--`, plus `-only-name <substring>` for stable selection. `dune exec src/Tests.exe -- -list-test` lists the cases, and `-only-name <substring>` (repeatable) runs every case whose `Suite:Name` label contains any given substring — combine it with `-list-test` to preview the matches. The outer `InvarGenT` root is omitted from that label, so a suite's cases start with `Suite:` (for example `Horn:...`); use a plain word such as `-only-name Horn` (or `-only-name Horn:`), because `-only-name ":Horn:"` matches nothing. Every `-only-name` pattern is checked up front, and a pattern that matches nothing aborts the whole selection with exit status 2 even when other `-only-name` patterns match. `-only-exact <name>` (repeatable) runs the one case whose full label is `<name>`, even when a sibling's label contains it: `-only-exact InvarGenT:liquid_gauss` leaves out `InvarGenT:liquid_gauss_harder`. `-list-names` prints the full label of each selected case, one per line; the case's `[time]` line shows it too. If two cases share a selected label, `-list-names` prints nothing and exits with status 2. Given both options, the run takes every case that either selects. A name that no case has, or that two cases share, aborts the selection with exit status 2. OUnit2's positional `-only-test <path>` paths (`InvarGenT:7:InvarGenT:N`) shift whenever a case is inserted earlier in the list, so prefer `-only-name` or `-only-exact` across rebases. `-slice k/n` runs the k-th of n slices that together cover the selected cases (CI sets `INVARGENT_TEST_SLICE=k/n` to split `dune test` across jobs). `-shards <n>` sets the number of workers, and `-runner sequential` runs the cases one at a time in a single process. Each non-skipped case prints its wall time, OCaml CPU time, and checker wall time (`[time]`).

Two `RationalSimplex` cases skip by default because their searches run for minutes. `INVARGENT_SIMPLEX_STOPS=1 dune exec src/Tests.exe -- -only-name '#1055: validation stops'` runs them.

The `HoleFill` cases check typed-hole reports against inference. Most cases generate small programs with one hole. Each fills the hole with a boolean, integers, a pair, a function, and expressions such as `u + 1` over the variables in scope, and compares what inference accepts with what the report admits. A filling refutes a report that excludes it at an input that the report's `given` line and the filled definition's inferred type both allow. For a hole in a local `let rec`, the inferred type of that function also says which arguments its calls can pass. So `k` refutes the goal `Integer n` in `let rec g = fun k -> ? in g 0 + 1` if inference then gives `g` the type `∀a. a → a`. If they share no input, the filling must not fit the report at all. The checker must accept the inferred type. Other cases put the case split `match True with ?` in place of the hole, and the split must report what the hole does. The arms of a split on `Signed n` have facts of their own, so one family fills them one at a time and compares each with its own report. `src/HoleFillTest.ml` lists the known disagreements by issue, and a case fails when its list is out of date in either direction. `INVARGENT_HOLE_SWEEP=SEED/COUNT dune exec src/Tests.exe -- -only-name '#1100: wide sweep'` draws up to COUNT programs per family from another seed. It draws half as many of `an argument beneath an opened package`, whose programs take much longer. It fails with every disagreement that the lists lack, including new programs with a known cause. `-only-name '#1436: wide sweep'` draws matches whose arms fix the type of one parameter and ask something of another, the integer `u`. There a filling alone cannot show that a report lost a requirement, because the callers have to meet it. So the test also puts values for `u` that the report admits into the program. `-only-name '#1171: wide sweep'` does the same with the case split, filling both of its arms, and `-only-name '#1207: wide sweep'` fills the arms on `Signed n`. A refused split must list its arms, none with a goal. The sweep also applies its replacement, and lists the program when inference does not finish it. `-only-name '#1206: wide sweep'` checks this for splits on an index that inference finds, and also that no filling reaches an arm marked `assert false`. `-only-name '#1528: wide sweep'` draws programs with two holes and judges the report on one of them. It fills the other hole with a value of any type, and then with a package that has no value, which can remove what the program asks after it. The report is wrong if it admits a filling that inference refuses beside both, or excludes one that inference accepts beside either.

A sweep lists a program that raises an exception among its disagreements and judges the rest. Its last line, `Hole sweep SEED/COUNT is complete` or `is INCOMPLETE`, says how many families finished and names those that did not. A sweep without that line was cut short too. The exit status is 0 when every family finished and found nothing new, 3 when every family finished and some found a disagreement that the lists lack, and 1 when a family stopped early or another case failed. `dune test` turns every failure into 1, so run a sweep with `dune exec`. OUnit stops a family after ten minutes, so choose COUNT to fit, or add `-runner sequential`, which has no limit but runs one family at a time.

`INVARGENT_HOLE_SWEEP_AGAIN=1` adds a second pass to the `#1100: wide sweep` and the `#1436: wide sweep`. It tries more fillings on each report that the first pass does not contradict: sums such as `u + neg v + 4`, a parameter used as a Boolean or under a bound, and a parameter applied or taken apart. They can show only that a report excludes too much. The last line of the sweep says how many reports were judged again. A report for which the pass has no filling is not among them, and neither are the reports of `an argument beneath an opened package`, for which the pass would take too long. The pass takes several times as long as the first one. It has a time limit for each filling, one for each program and one for each family. A program that reaches a limit is undecided, which is no agreement, and the last line counts these apart.

`python3 -B tools/compare_hole_sweeps.py BASE NEW DIR SEED/COUNT...` compares the hole sweeps of two commits program by program. It builds both commits in the new directory DIR and judges both with the test of NEW. It prints every verdict that differs, lists the right reports of BASE that NEW withholds, and exits 1 only when NEW has a disagreement that BASE lacks. It lists the programs that the second pass left undecided, and exits 3 when there are some and no new disagreement. When the test of NEW does not compile with BASE, `--judge base` judges both with the test of BASE. `--again` adds the second pass, and a right report that it contradicts no longer counts as withheld. `--reuse OLD` takes over the finished families of an earlier DIR whose inputs are all unchanged, and sweeps the rest. Each family runs in a process of its own, together with the same family of the other side, with a time limit that grows with COUNT. When one does not finish, the tool compares the others, names it in its last line, and exits 4 unless they already show a new disagreement. It also prints the command that sweeps only the missing families and takes the others from DIR. When `--reuse` finds nothing, the tool names the inputs that differ. `--merge COMMIT` compares the merge of NEW with COMMIT, which the tool makes without changing a branch. `--drop-builds` deletes both source trees with their builds after the comparison, and keeps what `--reuse` needs. `--family NAME` sweeps one family again on both sides, and `--timeout SECONDS` sets the limit. It needs `dune`, `ocaml` and z3 on `PATH`. It reads the rows that a sweep writes when `INVARGENT_HOLE_SWEEP_DIR` names an existing directory: one file per family, with a JSON object for each program. The object has the program's source (`program`), its verdict (`verdict`, and as the character `mark` explained in `src/HoleFillTest.ml`) what the verdict finds wrong, one string per filling (`wrong`), whether the second pass tried every filling on the report (`again`), and whether it reached a limit first (`undecided`).

`python3 -B tools/compare_generated.py BASE NEW DIR SEED/COUNT...` gives the compilers of two commits the same generated programs. It prints each program that BASE types and that NEW refuses or gives another type, and then exits 1. It also counts the types that differ only in the order of the bounds. The programs are chains of packages, or those of another generator, from `tools/generators` or your own: `--generator FILE` names a Python file whose function `program(rnd)` returns a program. A program that reaches the time limit counts neither as unchanged nor as lost. When some do and nothing is lost or changed, the exit status is 3. Below the counts, the tool names every undecided program, the side that is undecided (the base, the new commit or both), and the reason. `--reuse OLD` runs again only those programs and the ones whose compiler changed. `--relate` asks z3 how each changed type relates to the one of BASE. Where only the guard differs, the new guard is weaker, stronger, equivalent or unrelated. Otherwise the whole type is wider, narrower, equivalent or unrelated. What the tool cannot decide has a count of its own, and every changed type still gives exit status 1. `--refusals` lists the programs that both commits refuse with another message, another place or other notes. When some do and nothing is lost or changed, the exit status is 4. `--merge COMMIT` and `--drop-builds` are those of `tools/compare_hole_sweeps.py`. It needs `dune`, `ocaml`, `ocamlc` and z3 on `PATH`.

`python3 -B tools/compare_exports.py BASE NEW DIR` compares the OCaml that the compilers of two commits export for the programs of `examples/`, as written and with `-full_annot`. Each program gets the options that `src/FixtureRegistry.ml` and `bench/programs.tsv` of NEW give it. The tool does not run the checker. It prints each export that is lost or whose text differs. `--only NAME` picks a program, and `--slice K/N` every N-th program from the K-th. With `--ocamlc` the exports are also compiled, and `attempts.tsv` in DIR says which attempt of `ocamlc` accepts each one. `--texts SEED/COUNT` compares every text that the compiler would try for an export, and not only the first or the one that `ocamlc` accepts. It adds COUNT generated programs, because hardly any example needs the later texts. It also prints each export of NEW for which `ocamlc` accepts an earlier text and rejects a later one, unless it does so in BASE too. Both commits need the option `-ml_texts`, with which `invargent` writes these texts to a file. The exit statuses, the lines on undecided exports and the options `--reuse OLD`, `--merge COMMIT` and `--drop-builds` are those of `tools/compare_generated.py`.

`python3 tools/diff_hole_reports.py BASE NEW` compares two `invargent` executables on the hole programs of `src/InvarGenTTest.ml` and `src/HoleFillTest.ml`, or of the files that you name with `--source`. It prints each hole whose report changed and which of a few fillings the second compiler type-checks there. In a guard hole, it tries the edits that the two reports suggest instead. `refused` gives a type error, and `no verdict` says that the compiler stopped for another reason, such as a time limit. A tally at the end counts the fillings and the edits that type-check, are refused or get no verdict, and names the programs behind the last two groups by the numbers they have above. A refused filling can agree with the report, which may exclude it. The last line counts the programs that differ, the strings that gave no program, and the strings that use an undefined name, which show nothing about the reports. It needs `ocaml` on `PATH`. Some reports are made only with the checker on, such as the claim that `let f x y = if ? then x else y` needs no guard. The tool passes `-no_check` unless you add `--check`, which also needs z3.

The `GuardFill` cases do the same as `HoleFill` for a guard hole, `if ?`, `eif ?` or `when ?`. Each case puts the edit that the report suggests in place of the hole and infers the result. Where the report says that no guard is needed, it puts in a guard that tells inference nothing. Where the report says that no guard was found, it tries simple comparisons of the integers in scope, which can only refute the claim. A guard for which inference finds no answer leaves the claim open. `src/GuardFillTest.ml` lists the reports that inference is known not to confirm, and a case fails when its list is out of date in either direction. The suite judges a sample of each family of programs. `INVARGENT_GUARD_SWEEP=1 dune exec src/Tests.exe -- -only-name '#1158: wide sweep'` judges them all, and fails with every such report that the lists lack, every program that raises an exception, and every program that reaches the time limit before its report arrives or while its splice is inferred. It ends like a sweep of holes, with the line `Guard sweep 1 is complete` or `is INCOMPLETE` and the same exit statuses. When a family fails only for programs that reach the time limit, the status is 1.

To compare two builds, also set `INVARGENT_GUARD_SWEEP_DIR` to an existing directory. Each family then writes a new file there, with one JSON object per program: its source (`program`), its verdict (`mark`, a character explained at `mark` in `src/GuardFillTest.ml`) and the report's `claim`, or null. A family fails when anything already has the name of its file, so use an empty directory for each run.

CI pins z3 5.4.1 because resource counts depend on the solver version. Before changing the pin or the default `-check_rlimit`, run these two tests with the proposed settings.

```sh
dune exec src/Tests.exe -- \
  -only-name 'required verdict for moving_interval_guard' \
  -only-name 'required verdict for moving_native_menu'
```

`moving_interval_guard` and `moving_native_menu` must reach their expected verdicts under z3's resource limit alone. Both tests set the checker timeout to zero and fail if z3 leaves the verdict undecided. See `must_decide` and `expected_rejections` in [the fixture registry](src/FixtureRegistry.ml) for the required verdicts.

One `Checker` case runs [cvc5](https://github.com/cvc5/cvc5) and is skipped where `cvc5` is not on `PATH`. With `INVARGENT_REQUIRE_CVC5=1`, the case fails there instead. CI sets the variable and installs cvc5 1.5.0.

Set `INVARGENT_PROFILE=60` to sample the OCaml call stack every 10 ms of CPU time. The report on stderr lists the 60 functions that appeared in the most samples (inclusive) and the 60 that were on top most often (self). An empty or nonnumeric value gives 40 rows per table.

`INVARGENT_PROFILE_DEPTH` sets the number of raw frames to capture, including the sampling handler that the report drops. Values outside 2–4096 or invalid integers fall back to 200. The `at_limit` count tells you how many samples reached the limit and may have lost outer callers. OCaml can expand one raw frame into several inlined calls.

With `INVARGENT_PROFILE_FOLDED=1`, the profiler also counts every distinct stack from outermost caller to leaf, preserving recursive calls. The row limit applies only to the function tables. Deeper samples take more work, and the profiler keeps each distinct folded stack in memory until exit. The report prints one line per distinct stack, each naming every frame, so the folded lines can make up most of a log. To extract the stacks and their tick counts for a flame graph, run

```sh
INVARGENT_PROFILE=60 INVARGENT_PROFILE_DEPTH=1024 INVARGENT_PROFILE_FOLDED=1 invargent prog.gadt 2>profile.log
sed -n 's/^PROFILE folded //p' profile.log >stacks.folded
```

On normal exit, SIGINT or SIGTERM, the profiler takes a `Gc.quick_stat` snapshot before formatting the report. The `PROFILE gc` line gives allocation and promotion counts in words, collection counts, and current and peak major heap sizes in words. The counters include sampling and can lag until a collection. After a signal the process reports once and raises the same signal again. Both extra settings require `INVARGENT_PROFILE`.

For a recursive definition with a `test` and a guarded `assert false` arm, the numeric solver shares one `-guard_abduction_work` budget across comparison and call-key replays (8,000,000 by default). It counts abduction candidates and the rows derived by abduction and affine separator projections. With `-trace`, it reports the breakdown across separator projections, candidate validations, candidate attempts, candidate preparation, and other rows. The solver also stops after four required abductions exceed `-num_search_rows`. Either limit leaves inference without an answer unless the call-key admission check independently refutes the written contract. After four affine separator checks exceed their 1,000-row cap, the solver skips further separator projections for that definition while leaving the rest of the guarded search running.

`-trace` prints each search pass (its number and elapsed CPU time) and each answering numeric abduction call (`TRACE num_abd`: its site, `main` or `postcond`, attempt `split`, `unsplit`, `unsplit-fallback`, or a constant retry, `round_int`, and `retry_used`/`retry_limit` when a retry pool is active or the answer came from a keep-dead retry) to stderr, flushing each line as it runs so a stopped run still shows where it was. When a retry pool owned by `NumS.with_retry_budget` or an internal abduction retry closes, it prints a paired `TRACE num_retry` line with the retry `kind` (such as `abd.rounded_retry`, `abd.outer_witness`, `unsplit-fallback`, `keep-dead`, `const-retry-global`, or `const-retry-local`), candidates spent, limit, and whether the pool ran out, so failed retries are visible too. While a `-guard_abduction_work` budget is active, `TRACE num_retry` and `TRACE solve` lines end with `guard_work=<n>` before the time. This is the work charged to the definition's budget so far, so the difference between two successive totals is the work spent between those lines. After each inference that tests a guard hole's report, `TRACE guard_confirmation` gives its numeric charges and their limit. An edit is tested without a limit. `-trace` also prints each negative numeric proposal at `Abduction.neg_num`, showing the atoms sent to search and the atoms kept or dropped in the answer.

On `TRACE pass` lines, `pass_count` counts loop entries from one in each search, even when a retry revisits an earlier pass index.

`TRACE num_abd witness-order` records the source inequality and the leading derived row it displaces. The search promotes the source inequality when a source extremum shares its private witness.

`-trace_answers` prints each pass's proposed predicate answers to stderr, one line per predicate variable (`TRACE answer pass=N [restart] [retry] [supplier] kind=pre|post Xk = ... t=...s`), along with each `TRACE item` header. After a rigid failure, the flexible diagnostic re-solve adds `diagnostic_retry=flexible` to its item header. The second inference, which tries what a guard hole's report claims (an edit, or that no guard is needed), adds `guard_confirmation`. Pass-level `restart`, `retry`, and `supplier` tags appear on answer lines. Whole-solve retries (`TRACE solve retry=...`) appear only with `-trace`. Passing `-trace` alone omits `TRACE answer` lines, and passing both flags interleaves them with the pass and abduction lines.

The order sort models finite partial orders declared once per program with `order A <= B <= C, ...`, with implicit least element `⊥` (`\bot`) and greatest element `⊤` (`\top`, `top`). Order variables start with `o`, `p`, or `q`, and atomic order constraints use `≤` (`<=`) and `=`. Satisfiability checks exact finite-domain existence over the declared elements and `{⊥, ⊤}`, while implication uses reflexive-transitive closure; the independent checker encodes the declared poset as a finite SMT-LIB enumeration and enforces a single-term witness rule for order existentials.

The lattice sort models open-world distributive lattices declared with one or more `lattice A <= B, ...` items, where later declarations may add fresh generators without relating earlier ones. Lattice variables start with `e`, `f`, `g`, or `h`, and lattice terms combine constants, variables, `⊥`, and `⊤` with join (`⊔`, `\/`, `\sqcup`) and meet (`⊓`, `/\`, `\sqcap`), with meet binding tighter than join. Satisfiability and implication decide the open-world distributive lattice theory generated by the declared order and its two negative facts (no undeclared `a ≤ b`, and `a ≤ b ⊔ c` only when `a ≤ b` or `a ≤ c`, including `a ≰ ⊥`). Pure-lattice abduction and fixpoint iteration terminate without a pass budget because the semantic state space over finitely many variables and constants is finite. The independent checker encodes the declared principal up-sets plus one symbolic up-set coordinate as an SMT-LIB bitvector sort and enforces a lattice-term witness rule on existentials.

A ticked box marks a completed goal. An unticked goal that is under way says so after its version: *just started* (5%-25%), *in the middle* (25%-75%) or *finishing* (75%-95%).

Goals -- version targets may be reassigned:
- [x] New sort: order. (v2.1)
- [x] New sort: lattice. (v2.1)
- [x] Binomial heap example, in the numeric sort: all types are inferred, including that of `merge`. (v2.1)
- [x] Datatype-level invariants shared by all constructors of a datatype (#983). (v2.1) The checker also derives such invariants by itself (#37).
- [x] Solver directives in .gadt source code -- exposing the options available from the command-line interface (`#options`, #984). (v2.1)
- [ ] Or-patterns `p1 | p2` introducing disjunctions in premises, either eliminated by disjunction elimination or expanded by implication clause duplication -- depending on user-level option; preserved in exported code. (v2.1, *in the middle*) The parser gives each alternative a clause, and the export keeps the or-patterns that OCaml types and runs as those clauses (#985). There is no disjunction elimination yet.
- [x] Meta-automatic mode: retry with modified user-level parameter settings if inference fails (`-auto`, `-auto_timeout`, #986). (v2.2)
- [ ] Improve error reporting (likely culprit). (v2.2, *in the middle*) When a call violates a guard, the error points at that call if a bounded check can isolate it (#91). A reachable `assert false` is reported as such (#204). A type mismatch names the pattern that cannot match, or else the two places that disagree, where inference knows them. A recursive call that no key can type is named too. A constraint is reported where its constructor or function is used, not where it is declared (#987).
- [ ] Ability to parse `.gadti` and `.mli` files, and use them with the module access `open M`, `let open M in ...`, `M.(...)` and `M.x` syntaxes. (v2.3, *just started*) A `.gadti` parser exists, but only the tests use it (#477).
- [x] 'Update' and 'verify' modes of inference: use an existing `.gadti` file to provide a type annotation on the toplevel `.gadt` expressions (`-verify`, `-update`). (v2.3)
- [ ] Optimize, paying attention to the speed of the update mode. (v2.3)
- [x] OCaml-style records: construction, access, update and patterns (#991). A field name belongs to the record that the written types and the declarations give, or else to the last record that has it. Mutable and polymorphic fields are not supported. (v2.4)
- [x] More general `when` clauses for patterns: Boolean expressions beside the comparisons (#992). `Num` and `NumAdd` are factorized out of the `expr` type. (v2.4)
- [x] Polynomial index terms. They extend the two numeric sorts instead of forming a new sort (#149). (v2.4)
- [x] New sort: integers, alongside the rational sort `num` (#147). (v3.0)
- [x] Independent checker: verify the inferred types with the SMT solver z3 before writing any file (#16). (v3.0)
- [x] Typed holes, guard holes and case splits at a `?` in the source (#432). (v3.0)

Version 2.0 milestones are now completed:
- [x] Export to OCaml using built-in or pervasives OCaml types, in particular `bool` instead of `boolean`. (v1.1)
- [x] Support source code comments preserved in the AST. (v1.1)
- [x] Factorize to make extending and adding sorts easier. (v1.2)
- [x] Syntax for numeric multiplication by constant. (v1.2)
- [x] Add equations with a variable as LHS and `min` or `max` as RHS to the numerical sort. (v1.2)
- [x] `when` clauses for patterns, currently only for numerical inequalities. (v1.2)
- [x] Include negative numerical constraints (from `assert false`) as positive facts in numerical abduction, using disjunction elimination. (v1.2)
- [x] Add inequalities with a variable as one side and `min` as LHS or `max` as RHS to the numerical sort. (v1.2)
- [x] Flagship example: AVL tree from OCaml standard library (height imbalance limited by 2). (v1.2)
- [x] Option to detect all dead code. (v1.2.1)
- [x] Improve coverage for examples from Chuan-kai Lin's PhD thesis. (v2.0)
- [x] Improve coverage for DML / Liquid Types examples. (v2.0)
- [x] if-then-else syntax. (v2.0)

Version 1.0 milestones are now completed:
- [x] Setup project. Parse and pretty-print.
- [x] Generate constraints.
- [x] Normalize constraints.
- [x] Abduction for terms. Multisort abduction part 1.
- [x] Abduction for linear systems. Multisort abduction part 2.
- [x] Multisort disjunction elimination (includes anti-unification).
- [x] Disjunction elimination for linear systems.
- [x] Solve for predicate variables related to recursive definitions. Iterate till fixpoint part 1.
- [x] Solve for predicate variables related to existential types. Iterate till fixpoint part 2.
- [x] Enforce convergence for numerical constraints. (Required for postconditions.)
- [x] Factorize joint constraint abduction scheme for use across sorts.
- [x] Add more tests and resolve issues that emerge.
- [x] Export (print) a file with inferred types, and OCaml source. Collect examples, write user documentation.
