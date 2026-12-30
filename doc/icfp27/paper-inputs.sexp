; The files that decide what paper.pdf says. `@paper` and `@paper-check` build
; from them, and `@paper-lag` compares them with the digests `@paper` recorded.
; An input listed anywhere else would change the PDF without a warning.
(build-paper.sh
 count_checker.ml
 %{project_root}/src/Checker.ml
 %{project_root}/src/Smt.ml
 gen_numbers.py
 %{project_root}/bench/results/results.csv
 %{project_root}/bench/results/floor_division.csv
 (glob_files %{project_root}/examples/*_exact.gadt)
 (glob_files %{project_root}/bench/floor/*.gadt)
 (glob_files %{project_root}/bench/results/invariant_retries.csv)
 (glob_files %{project_root}/bench/results/quantified_queries.csv)
 (glob_files %{project_root}/bench/results/default_search.csv)
 (glob_files %{project_root}/bench/results/query_times.csv)
 %{project_root}/bench/results/checker_solvers.csv
 %{project_root}/bench/results/round_trip.csv
 %{project_root}/bench/results/pre_witness.csv
 %{project_root}/bench/results/witness_queries.csv
 %{project_root}/bench/results/entry_any.csv
 %{project_root}/bench/results/ablation.csv
 (glob_files %{project_root}/bench/results/cross_host.json)
 (glob_files %{project_root}/bench/results/mutation/*.csv)
 (glob_files %{project_root}/bench/results/search_faults/*.csv)
 %{project_root}/bench/results/search_faults/manifest.tsv
 %{project_root}/bench/results/toolchain.txt
 %{project_root}/bench/dsolve.tsv
 %{project_root}/bench/liquidhaskell.tsv
 paper.tex
 refs.bib
 (glob_files sec-*.tex)
 appendix.tex)
