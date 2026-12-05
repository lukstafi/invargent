# Design decisions taken without the maintainer in the loop

A ledger, not a design record: one row per design decision that a wave coordinator or a worker
took so that work could go on, for the maintainer to review afterwards. A decision that would once
have waited for an answer is taken, written up as a comment on its issue, and listed here. The
comment is the record; the row is a pointer to it.

- **A row is added** when its decision comment is posted and the issue gets the `design-joint`
  label. A wave's rows land together, in the one close-out commit its coordinator makes, so workers
  do not all edit this file; a session outside a wave adds its row in the PR that acts on the
  decision.
- **Newest first**: a new block of rows goes directly under the header row.
- **Who decided** is `maintainer`, `coordinator of <wave>`, or `worker` with the wave or session it
  worked in.
- **Status** is the maintainer's to change: `unreviewed` until read, then `ok`, or `revisit` when
  the call should be reopened, with the reason on the issue.

Decisions the maintainer took directly (for example #24's timing, decided 24 Nov, and the
semantics of #26 and #28, decided 30 Nov) are recorded on their issues and are not repeated here.

| Date | Issue | The call | Who decided | Decision | Status |
| --- | --- | --- | --- | --- | --- |
| 2026-12-04 | [lukstafi/invargent#24](https://github.com/lukstafi/invargent/issues/24) | The proposer interface has two kinds of strategy: one proposes an answer, the other changes the problem. | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/24#issuecomment-7414996578) | unreviewed |
| 2026-12-04 | [lukstafi/invargent#139](https://github.com/lukstafi/invargent/issues/139) | `-check_timeout 0` gives diagnosis no wall-clock budget, rather than skipping it. Under cvc5, a client-side timeout that restarts the solver enforces the remaining allowance. | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/139#issuecomment-7414995309) | unreviewed |
| 2026-12-04 | [lukstafi/invargent#136](https://github.com/lukstafi/invargent/issues/136) | Arithmetic stays in big numbers, with a bounded numeric error only where an `int` is truly required. | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/136#issuecomment-7414994215) | unreviewed |
| 2026-12-04 | [lukstafi/invargent#135](https://github.com/lukstafi/invargent/issues/135) | A non-point band is refuted through a bounded cover of integer points, not an exact integer feasibility check. | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/135#issuecomment-7414993026) | unreviewed |
| 2026-12-04 | [lukstafi/invargent#129](https://github.com/lukstafi/invargent/issues/129) | A written precondition on an annotated `let rec` is a premise of the body, as it is on `let` (#77). | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/129#issuecomment-7414992008) | unreviewed |
| 2026-12-04 | [lukstafi/invargent#126](https://github.com/lukstafi/invargent/issues/126) | Probe t79's empty-premise variant first. Remove the `discard_dead:false` retry and its ablation row only if no live case turns up. | coordinator of wave-20261204-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/126#issuecomment-7414990957) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#94](https://github.com/lukstafi/invargent/issues/94) | `src/Tests.exe` joins the default Dune alias, rather than `AGENTS.md` documenting `dune build @all`. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/94#issuecomment-7378240708) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#91](https://github.com/lukstafi/invargent/issues/91) | A top-level handler turns a stray `Not_found` on the inference path into an internal error naming the item; an audit of each lookup follows behind it. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/91#issuecomment-7378239023) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#89](https://github.com/lukstafi/invargent/issues/89) | A constructor whose extrema collapse prints `i = j`, rather than dropping the trivial atoms. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/89#issuecomment-7378237634) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#82](https://github.com/lukstafi/invargent/issues/82) | `Checker.diagnose` spends one total time budget per program, rather than a smaller share of the limit per query. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/82#issuecomment-7378235810) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#56](https://github.com/lukstafi/invargent/issues/56) | Provenance is marked both ways: a flag on `ILetRecVal`/`ILetVal` and an origin on each `Extype`. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/56#issuecomment-7378233778) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#81](https://github.com/lukstafi/invargent/issues/81) | The exported Horn clauses carry the derived datatype invariants as premises. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/81#issuecomment-7378232042) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#65](https://github.com/lukstafi/invargent/issues/65) | The tool prints `refuted` or `undecided` on the first line of a checker rejection, and `bench/evaluate.py` records that word. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/65#issuecomment-7378230526) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#57](https://github.com/lukstafi/invargent/issues/57) | A test checks every `test_case` with options against its `bench/programs.tsv` row; the suite does not read `programs.tsv`. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/57#issuecomment-7378229107) | unreviewed |
| 2026-12-03 | [lukstafi/invargent#43](https://github.com/lukstafi/invargent/issues/43) | A first `abd_simple` search's candidates are bounded by a new flag, not by redefining `-num_abduction_timeout`. | coordinator of wave-20261203-invargent (Claude Opus 5.5) | [comment](https://github.com/lukstafi/invargent/issues/43#issuecomment-7378227537) | unreviewed |
