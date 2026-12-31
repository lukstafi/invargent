# Checked inference

The compiler, examples, expected signatures and program manifest come from
the revision in `bench/results/results.csv`. The published data and the scripts
that turn them into the paper's tables come from the later publication snapshot.

## Build and replay

From the unpacked directory, use OCaml 5.5.1 with Dune 3, num and ounit2,
and Python 3.10 or later. Replaying the tables needs no solver.

```sh
set -e
dune build
mkdir replay
ocaml doc/icfp27/count_checker.ml . > replay/checker-lines.tex
python3 doc/icfp27/gen_numbers.py --out replay
for name in checker-lines numbers tables; do
    cmp "doc/icfp27/$name.tex" "replay/$name.tex"
done
```

Use an absent `replay` directory. If interrupted, start again in a fresh
unpacking. The comparisons cover the checker size and the generated numbers
and tables. They do not rerun inference or measure timings.

## Experiments

`bench/results/toolchain.txt` records the solver versions and limits.
`bench/setup.sh --solvers` sets up Z3 (including Spacer), Eldarica and Golem.
The separate checker comparison records its cvc5 version in
`bench/results/checker_solvers.csv`. See `bench/liquid/README.md` for the
pinned LiquidHaskell build and the annotation checks in `bench/liquid/check.py`.

`bench/liquid/check_upstream.py` checks the upstream LiquidHaskell signature
counts and source ranges in `bench/liquid/README.md` and `bench/dsolve.tsv`.
The archive omits those two external repositories. Fetch only their pinned
commits into fresh bare repositories without history and pass both paths to
the script (existing local clones that contain those commits also work):

```sh
set -e
git init --bare replay/upstream/liquidhaskell
git -C replay/upstream/liquidhaskell fetch --depth=1 \
    https://github.com/ucsd-progsys/liquidhaskell.git \
    d82390c815d53461a85aa5eaf0eed660f337f5cf
git init --bare replay/upstream/liquidhaskell-tutorial
git -C replay/upstream/liquidhaskell-tutorial fetch --depth=1 \
    https://github.com/ucsd-progsys/liquidhaskell-tutorial.git \
    077437f37e77d13a28ffabbf9be0330f88055ba6
python3 bench/liquid/check_upstream.py \
    replay/upstream/liquidhaskell replay/upstream/liquidhaskell-tutorial
```

For a fresh evaluation of one example with Git and the solvers on PATH, run

```sh
python3 bench/evaluate.py --out replay/sample affine_quarters
```

The result headers retain the measured revisions. Compiler and fixture hashes
describe the original runs, before redaction of author credits in comments.
The retry table identifies the copy of the results with the host name removed.
The drivers `pre_witness.py`, `witness_queries.py`, `invariant_replay.py`,
`quantified_queries.py`, `default_search.py`, `query_times.py` and `strategy_runs.py`
require Git history, which this archive omits. The mutation study checks its original
input hashes, so it also needs the unredacted fixtures. The search-fault
patches (`bench/search_faults/*.patch`) and recorded study CSVs
(`bench/results/search_faults/*.csv`) come from the publication snapshot and
likewise replay from the recorded CSVs without Git history. Use the recorded
CSVs for those stages.
The repository test suite also uses material outside the archive.

`bench/results/linux` has the tables of the second machine. This command
compares them with those of the first and fails if anything but a time differs:

```sh
set -e
for table in results entry_any floor_division; do
    python3 bench/compare.py --fail-on-diff \
        "bench/results/$table.csv" "bench/results/linux/$table.csv"
done
python3 bench/compare.py --ablation --fail-on-diff \
    bench/results/ablation.csv bench/results/linux/ablation.csv
```

## Proofs

`proofs/InvarGenT.lean` imports the modules cited in the checker section and
the appendix. With Lean 4.19.0, run `cd proofs && lake build`.
