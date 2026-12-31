#!/usr/bin/env python3
r"""Regression tests for the paper's numbers, and for the two lists that
`.github/workflows/paper.yml` repeats: the TeX packages and the paper's inputs.

The limit checks pin literal TeX fragments in the evaluation, appendix and
generated table. They do not parse TeX or look for limits in other prose.

Boundary for the Ubuntu TeX package list parsers (`_parse_readme_apt_tex_packages`
and `_parse_workflow_apt_tex_packages`):
- Recognized forms (closed allowlist):
  - `README.md`: a single column-one triple-backtick fenced block containing one
    backslash-continued command `sudo apt-get install <pkg>...` (indented fences
    containing that command fail closed).
  - `.github/workflows/paper.yml`: a single step named
    `Install TeX packages from README.md` whose literal `run: |` block (dedented
    by the first non-empty content line's leading space count) contains one
    backslash-continued command
    `.github/scripts/install-paper-deps.sh <pkg>...`.
  - Lines are split on physical newlines (`\n` / `\r\n`) only, POSIX `\<newline>`
    pairs are deleted verbatim, and package tokens are split only on ASCII spaces
    and tabs and must match `^[a-z0-9][a-z0-9+.-]*$` with no duplicates.
- Deliberately not read: prose outside fenced blocks, `tlmgr install` blocks,
  other workflow steps, YAML anchors/folded blocks, or arbitrary shell syntax.
  Missing, duplicated, unclosed, or malformed blocks fail closed with ValueError.

Boundary for the path filter (`_parse_paper_inputs`, `_parse_workflow_paths` and
`_path_pattern`):
- Recognized forms (closed allowlist):
  - `doc/icfp27/paper-inputs.sexp`: one list whose items are paths and
    `(glob_files <path>)`, with `;` comments. A path is relative to the file or
    starts with `%{project_root}/`. It may hold `*`, and none of the other
    characters that Dune's globs or strings give a meaning.
  - `.github/workflows/paper.yml`: the only `paths:` list, one single-quoted
    pattern per line. In a pattern, `**` matches any characters and `*` any but
    `/`.
- Deliberately not read: `..` in a path, `!` and the other pattern characters
  `?`, `+`, `[` and `]`, and every other Dune or YAML form. These fail closed
  with ValueError.
"""
import copy
import csv
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

if __package__:
    from . import gen_numbers
    from .gen_numbers_test_support import (
        create_floor_placeholders,
        run_gen_numbers,
        run_gen_numbers_on_raw,
        run_gen_numbers_on_results,
    )
else:
    import gen_numbers
    from gen_numbers_test_support import (
        create_floor_placeholders,
        run_gen_numbers,
        run_gen_numbers_on_raw,
        run_gen_numbers_on_results,
    )

DOC_DIR = Path(__file__).absolute().parent
ROOT = DOC_DIR.parent.parent


def _temp_parent():
    parent = os.environ.get("RUNNER_TEMP")
    return parent if parent and os.path.isdir(parent) else None


def _read_csv_header(csv_path):
    comments = []
    with open(csv_path, encoding="utf-8", newline="") as f:
        lines = iter(f)
        first = None
        for line in lines:
            if line.startswith("#"):
                comments.append(line)
            else:
                first = line
                break
        if first is None:
            return comments, []
        reader = csv.DictReader([first])
        return comments, list(reader.fieldnames or [])


def _resource_warning_env():
    return dict(os.environ, PYTHONWARNINGS="error::ResourceWarning")


def _run_gen_numbers(args):
    return run_gen_numbers(args, env=_resource_warning_env())


def _run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out"):
    return run_gen_numbers_on_raw(
        tmp, raw_csv, out_name=out_name, env=_resource_warning_env()
    )


def _read_csv_with_header(csv_path):
    comments = []
    with open(csv_path, encoding="utf-8", newline="") as f:
        body_lines = []
        in_header = True
        for line in f:
            if in_header and line.startswith("#"):
                comments.append(line[1:].strip())
            else:
                in_header = False
                body_lines.append(line)
    if not body_lines:
        return comments, [], []
    reader = csv.DictReader(body_lines)
    return comments, list(reader.fieldnames or []), list(reader)


def _parse_tex_macros(tex_text):
    return dict(re.findall(r"\\newcommand\{\\N([A-Za-z]+)\}\{(.*)\}", tex_text))


def _run_gen_numbers_on_results(
    tmp,
    *,
    label,
    results_bytes=None,
    floor_bytes=None,
    entry_any_bytes=None,
    ablation_bytes=None,
    toolchain_bytes=None,
    cross_host_bytes=None,
    drop_files=(),
):
    return run_gen_numbers_on_results(
        tmp,
        results_bytes=results_bytes,
        floor_bytes=floor_bytes,
        entry_any_bytes=entry_any_bytes,
        ablation_bytes=ablation_bytes,
        toolchain_bytes=toolchain_bytes,
        cross_host_bytes=cross_host_bytes,
        drop_files=drop_files,
        root_name=f"{label}-root",
        out_name=f"{label}-out",
        env=_resource_warning_env(),
    )


def _serialize_csv(header, fieldnames, rows):
    buf = io.StringIO()
    for h in header:
        buf.write("# " + h + "\n")
    writer = csv.DictWriter(buf, fieldnames=fieldnames, extrasaction="ignore")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode("utf-8")


def _run_gen_numbers_on_rows(tmp, header, fieldnames, rows, *, out_name="out"):
    return _run_gen_numbers_on_raw(
        tmp, _serialize_csv(header, fieldnames, rows), out_name=out_name
    )


_APT_PKG_RE = re.compile(r"^[a-z0-9][a-z0-9+.-]*$")


def _read_raw_utf8(path):
    """Read UTF-8 bytes without universal-newline translation so bare CR survives."""
    return Path(path).read_bytes().decode("utf-8")


def _split_physical_lines(text):
    """Split only on physical LF/CRLF newlines (never Unicode line separators)."""
    lines = text.replace("\r\n", "\n").split("\n")
    if any("\r" in line for line in lines):
        raise ValueError("bare carriage return in input")
    return lines


def _dedent_yaml_literal_block(lines, *, run_indent):
    """Strip YAML `|` block scalar indentation taken from the first content line.

    Content after that space prefix (including leading tabs) is preserved for
    the shell tokenizer; any under-indented non-empty line fails closed.
    """
    scalar_indent = None
    leading_blank_lens = []
    for line in lines:
        if line.strip(" "):
            lead_spaces = len(line) - len(line.lstrip(" "))
            if lead_spaces <= run_indent:
                raise ValueError("paper.yml: invalid indentation in YAML literal block")
            scalar_indent = lead_spaces
            break
        leading_blank_lens.append(len(line))
    if scalar_indent is None:
        return []
    if any(n > scalar_indent for n in leading_blank_lens):
        raise ValueError("paper.yml: over-indented blank line before YAML literal content")
    prefix = " " * scalar_indent
    dedented = []
    for line in lines:
        if not line.strip(" "):
            dedented.append("" if len(line) <= scalar_indent else line[scalar_indent:])
        else:
            if not line.startswith(prefix):
                raise ValueError(
                    "paper.yml: under-indented line in YAML literal block"
                )
            dedented.append(line[scalar_indent:])
    return dedented


def _join_backslash_lines(lines):
    """Remove POSIX `\\<newline>` line continuations verbatim, preserving spaces."""
    joined = []
    cur = []
    for line in lines:
        if not line.strip(" \t"):
            if cur:
                raise ValueError("blank line inside backslash-continued command")
            continue
        if re.search(r"\\[ \t]+$", line):
            raise ValueError("whitespace after trailing backslash in command")
        if line.endswith("\\"):
            cur.append(line[:-1])
        else:
            cur.append(line)
            joined.append("".join(cur))
            cur = []
    if cur:
        raise ValueError("dangling trailing backslash in command")
    return joined


def _shell_split_ascii(text):
    """Split on ASCII spaces and tabs only (nonbreaking spaces stay in tokens)."""
    trimmed = text.strip(" \t")
    if not trimmed:
        return []
    return re.split(r"[ \t]+", trimmed)


def _validate_packages(tokens, *, source):
    if not tokens:
        raise ValueError(f"{source}: empty package list")
    seen = set()
    for tok in tokens:
        if not _APT_PKG_RE.match(tok):
            raise ValueError(f"{source}: unexpected token {tok!r}")
        if tok in seen:
            raise ValueError(f"{source}: duplicate package {tok!r}")
        seen.add(tok)
    return tokens


def _parse_readme_apt_tex_packages(text):
    """Parse the single column-one `sudo apt-get install` fenced block in README.md."""
    matches = []
    lines = _split_physical_lines(text)
    fence_open_re = re.compile(r"^([ \t]*)```")
    fence_close_re = re.compile(r"^([ \t]*)```[ \t]*$")
    i = 0
    while i < len(lines):
        m_open = fence_open_re.match(lines[i])
        if m_open:
            open_indent = m_open.group(1)
            block = []
            i += 1
            closed = False
            close_indent = ""
            while i < len(lines):
                m_close = fence_close_re.match(lines[i])
                if m_close:
                    closed = True
                    close_indent = m_close.group(1)
                    break
                block.append(lines[i])
                i += 1
            if not closed:
                raise ValueError("README.md: unclosed fenced code block")
            if any(line.lstrip(" \t").startswith("sudo apt-get install ") for line in block):
                if open_indent or close_indent:
                    raise ValueError("README.md: indented fenced code block is not supported")
                cmds = _join_backslash_lines(block)
                if len(cmds) != 1:
                    raise ValueError(
                        f"README.md: expected 1 apt-get command in block, got {len(cmds)}"
                    )
                cmd = cmds[0].lstrip(" \t")
                prefix = "sudo apt-get install "
                if not cmd.startswith(prefix):
                    raise ValueError(f"README.md: unexpected command prefix: {cmd!r}")
                matches.append(
                    _validate_packages(
                        _shell_split_ascii(cmd[len(prefix):]), source="README.md"
                    )
                )
        i += 1
    if len(matches) != 1:
        raise ValueError(
            f"README.md: expected 1 `sudo apt-get install` fenced block, found {len(matches)}"
        )
    return matches[0]


def _parse_workflow_apt_tex_packages(text):
    """Parse the `Install TeX packages from README.md` step in paper.yml."""
    lines = _split_physical_lines(text)
    step_re = re.compile(r"^( *)-[ \t]+name:[ \t]+Install TeX packages from README\.md[ \t]*$")
    matches = []
    i = 0
    while i < len(lines):
        m = step_re.match(lines[i])
        if m:
            step_indent = len(m.group(1))
            i += 1
            run_indent = None
            while i < len(lines):
                line = lines[i]
                if line.strip(" \t") and (len(line) - len(line.lstrip(" "))) <= step_indent:
                    break
                if re.match(r"^ +run:[ \t]*\|[ \t]*$", line):
                    run_indent = len(line) - len(line.lstrip(" "))
                    i += 1
                    break
                i += 1
            if run_indent is None:
                raise ValueError("paper.yml: missing `run: |` in Install TeX packages step")
            block = []
            while i < len(lines):
                line = lines[i]
                if line.strip(" \t") and (len(line) - len(line.lstrip(" "))) <= run_indent:
                    break
                block.append(line)
                i += 1
            cmds = _join_backslash_lines(
                _dedent_yaml_literal_block(block, run_indent=run_indent)
            )
            if len(cmds) != 1:
                raise ValueError(
                    f"paper.yml: expected 1 installer command in step, got {len(cmds)}"
                )
            cmd = cmds[0].lstrip(" \t")
            prefix = ".github/scripts/install-paper-deps.sh "
            if not cmd.startswith(prefix):
                raise ValueError(f"paper.yml: unexpected command prefix: {cmd!r}")
            matches.append(
                _validate_packages(
                    _shell_split_ascii(cmd[len(prefix):]), source="paper.yml"
                )
            )
            continue
        i += 1
    if len(matches) != 1:
        raise ValueError(
            f"paper.yml: expected 1 `Install TeX packages from README.md` step, found {len(matches)}"
        )
    return matches[0]


class CheckerLinesTest(unittest.TestCase):
    # The runtest rule passes the toplevel of the compiler dune builds with,
    # which need not be the first `ocaml` on PATH. A direct run uses PATH.
    OCAML = os.environ.get("INVARGENT_OCAML", "ocaml")

    def test_counts_nonblank_lines_outside_ocaml_comments(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "Checker.ml").write_text(
                "(** Documentation *)\n  \t\n"
                "let x = 1 (* outer\n"
                "  (* inner *)\n"
                "  still in the comment\n"
                "*) let y = 2 (* trailing *)\n", encoding="utf-8")
            (src / "Smt.ml").write_text(
                'let mul = "(* "\n'
                'let literal = {|\n\n(* text *)\n|}', encoding="utf-8")
            proc = subprocess.run(
                [self.OCAML, str(DOC_DIR / "count_checker.ml"), tmp],
                capture_output=True, text=True, timeout=30)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stdout, "\\newcommand{\\NCheckerLines}{6}\n")

    def test_committed_count_matches_checker_sources(self):
        # The paper prints this count. Before this comparison, an edit to the
        # checker left it stale until the artifact was packaged (#995).
        # Only a direct run may skip: a toplevel named by the rule must run.
        if "INVARGENT_OCAML" not in os.environ and shutil.which("ocaml") is None:
            self.skipTest("ocaml is not on PATH, so checker-lines.tex is not compared")
        proc = subprocess.run(
            [self.OCAML, str(DOC_DIR / "count_checker.ml"), str(ROOT)],
            capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, 0, proc.stderr.decode(errors="replace"))
        # Bytes, as package_artifact.py compares them: a CRLF copy is stale too.
        self.assertEqual(
            proc.stdout, (DOC_DIR / "checker-lines.tex").read_bytes(),
            "doc/icfp27/checker-lines.tex is stale; regenerate it with "
            "`ocaml doc/icfp27/count_checker.ml . > doc/icfp27/checker-lines.tex` "
            "or `dune build @paper`")


class GenNumbersCliTest(unittest.TestCase):
    def test_reports_missing_solver_column_without_rows(self):
        # A header-only or empty table missing a required solver column gets
        # the regeneration message, not a crash on empty medians further on.
        comments, cols = _read_csv_header(ROOT / "bench" / "results" / "results.csv")
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-no-solver-", dir=_temp_parent()
        ) as tmp:
            for solver in ("spacer", "spacer_int", "eldarica"):
                with self.subTest(solver=solver):
                    dropped = {solver, solver + "_time", solver + "_model"}
                    fieldnames = [c for c in cols if c not in dropped]
                    buf = io.StringIO()
                    for line in comments:
                        buf.write(line)
                    csv.DictWriter(buf, fieldnames=fieldnames).writeheader()
                    proc, _ = _run_gen_numbers_on_raw(
                        tmp, buf.getvalue().encode("utf-8"), out_name="out-" + solver
                    )
                    self.assertNotEqual(proc.returncode, 0, solver)
                    self.assertIn("has no column for %s, %s_time, %s_model:" % ((solver,) * 3),
                                  proc.stderr)
                    self.assertIn("rerun bench/evaluate.py", proc.stderr)
                    self.assertNotIn("Traceback", proc.stderr)
            with self.subTest(solver="empty"):
                proc, _ = _run_gen_numbers_on_raw(tmp, b"", out_name="out-empty")
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("has no column for spacer, spacer_time, spacer_model, "
                              "spacer_int, spacer_int_time, spacer_int_model, "
                              "eldarica, eldarica_time, eldarica_model:", proc.stderr)
                self.assertIn("rerun bench/evaluate.py", proc.stderr)
                self.assertNotIn("Traceback", proc.stderr)

    def test_refuses_missing_solver_column_on_the_committed_table(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for solver in ("spacer", "spacer_int", "eldarica"):
                for column in (solver, solver + "_time", solver + "_model"):
                    with self.subTest(column=column):
                        proc, out_dir = _run_gen_numbers_on_rows(
                            tmp, header, [c for c in cols if c != column], rows,
                            out_name="out-" + column)
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn(f"gen_numbers.py: results.csv has no column for {column}:",
                                      proc.stderr)
                        self.assertEqual(list(out_dir.iterdir()), [])

    def test_results_commit_is_clean(self):
        # floor_division.csv is the only other table read for this revision
        # when there is no cross-host summary, so the two agree in each case.
        toolchain = (ROOT / "bench/results/toolchain.txt").read_bytes()
        floor = (ROOT / "bench/results/floor_division.csv").read_bytes()
        commit = re.search(rb"^invargent: (.*)$", toolchain, re.M).group(1)
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for i, (value, clean) in enumerate((
                    (commit, True), (commit + b" (uncommitted changes)", False),
                    (commit + b" (compiler not verified: --no-build)", False),
                    (b"unknown", False), (commit[:12], False), (None, False))):
                with self.subTest(value=value):
                    line = b"" if value is None else b"invargent: " + value
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp, label=f"commit-{i}", toolchain_bytes=toolchain.replace(b"invargent: " + commit, line),
                        floor_bytes=floor.replace(commit, value or commit),
                        drop_files=("cross_host.json",))
                    if clean:
                        self.assertEqual(proc.returncode, 0, proc.stderr)
                        macros = _parse_tex_macros(
                            (out_dir / "numbers.tex").read_text(encoding="utf-8"))
                        self.assertEqual(macros["ResultsCommit"], commit[:7].decode())
                    else:
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn("toolchain.txt must name a full, clean compiler commit",
                                      proc.stderr)
                        self.assertEqual(list(out_dir.iterdir()), [])

    def test_every_table_names_a_clean_commit(self):
        """Mark one table at a time as --no-build does, beside a clean toolchain.txt."""
        source = ROOT / "bench/results"
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = Path(tmp) / "results"
            for name in ("mutation", "search_faults"):
                shutil.copytree(source / name, results / name, copy_function=shutil.copyfile)
            # cross_host.json would refuse any changed table by its digest.
            for name in ("results.csv", "floor_division.csv", "entry_any.csv", "ablation.csv",
                         "invariant_retries.csv", "round_trip.csv", "checker_solvers.csv",
                         "quantified_queries.csv", "pre_witness.csv", "witness_queries.csv",
                         "default_search.csv", "query_times.csv",
                         "toolchain.txt"):
                shutil.copyfile(source / name, results / name)
            args = ["--results-dir", str(results), "--out", tmp]
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            marked = 0
            for path in sorted(results.rglob("*.csv")):
                clean = path.read_bytes()
                changed = re.sub(rb"^(# invargent: .*)$",
                                 rb"\1 (compiler not verified: --no-build)", clean, flags=re.M)
                if changed == clean:
                    continue
                marked += 1
                # The fault study would refuse a changed ablation.csv by its digest.
                faults = results / "search_faults"
                hidden = path.name == "ablation.csv"
                if hidden:
                    faults.rename(Path(tmp) / "hidden")
                path.write_bytes(changed)
                with self.subTest(table=str(path.relative_to(results))):
                    proc = _run_gen_numbers(args)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertRegex(proc.stderr, re.escape(path.name) +
                                     ": must name a full, clean compiler commit, found .*--no-build")
                path.write_bytes(clean)
                if hidden:
                    (Path(tmp) / "hidden").rename(faults)
            self.assertEqual(marked, 18)

    def test_floor_division_counts(self):
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
        expected = {"Runs": 61, "Plain": 8, "Callers": 15, "Refuted": 14, "Existential": 10,
                    "Universal": 9, "Fft": 5, "FftHeads": 4}
        prose = (DOC_DIR / "sec-eval.tex").read_text()
        for suffix, count in expected.items():
            self.assertEqual(saved.get("Floor" + suffix), str(count), suffix)
            self.assertIn(r"\NFloor" + suffix + "{}", prose)

    def test_floor_division_rerun(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = Path(tmp) / "results"
            results.mkdir()
            for name in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt"):
                shutil.copy(ROOT / "bench/results" / name, results)
            path = results / "floor_division.csv"
            header, cols, rows = _read_csv_with_header(ROOT / "bench/results" / path.name)
            args = ["--results-dir", str(results), "--out", tmp]
            path.write_bytes(_serialize_csv(["invargent: " + "0" * 40], cols, rows))
            proc = _run_gen_numbers(args)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("floor_division.csv: revision differs", proc.stderr)
            for bad, message in [
                ([r for r in rows if r["program"] != "liquid_fft_full"], "missing runs"),
                (rows[:-1], "missing runs"),
                (rows + rows[:1], "duplicate run"),
                ([dict(rows[0], outcome="unknown"), *rows[1:]], "invalid outcome"),
                ([dict(rows[0], outcome="rejects"), *rows[1:]], "control"),
                ([dict(r, outcome="accepts") if r["variant"] == "original" else r
                  for r in rows], "expected checker rejects for"),
                ([dict(r, outcome="checker rejects") if r["variant"] == "universal"
                  else r for r in rows], "checker refuted"),
            ]:
                with self.subTest(message=message):
                    path.write_bytes(_serialize_csv(header, cols, bad))
                    proc = _run_gen_numbers(args)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(path.name, proc.stderr)
                    self.assertIn(message, proc.stderr)
                    self.assertFalse((Path(tmp) / "numbers.tex").exists())

            # These runs now succeed. Only the generated universal variant
            # should raise its contract's count.
            for row in rows:
                if row["variant"] == "liquid_fft.existential.hoisted.gadt":
                    row["outcome"] = "accepts"
                if row["program"] == "liquid_bsearch2" and row["variant"] == "universal":
                    row["outcome"] = "accepts"
                if row["program"] == "liquid_heapsort" and row["variant"] == "original":
                    row["outcome"] = "accepts"
            path.write_bytes(_serialize_csv(header, cols, rows[::-1]))
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text())
            self.assertEqual(updated["FloorExistential"], "10")
            self.assertEqual(updated["FloorUniversal"], "10")
            self.assertEqual(updated["FloorRefuted"], "14")

    def test_solver_agreement(self):
        root = ROOT / "bench/results"
        header, fields, rows = _read_csv_with_header(root / "checker_solvers.csv")
        _, _, main = _read_csv_with_header(root / "results.csv")

        def inputs(table):
            return [(r["program"], r["fixture_sha256"], gen_numbers.search_flags(r))
                    for r in table]

        self.assertCountEqual(inputs(rows), inputs(main))
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
        self.assertEqual(int(macros["SolverPrograms"]), len(rows))
        self.assertEqual(int(macros["SolverQueries"]),
                         sum(int(r["sat"]) + int(r["unsat"]) for r in rows))
        self.assertGreater(int(macros["SolverQueries"]), 0)
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = Path(tmp) / "results"
            results.mkdir()
            for name in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt",
                         "floor_division.csv"):
                shutil.copy(root / name, results)
            path = results / "checker_solvers.csv"
            changed = [dict(rows[0], z3_only="1"), *rows[1:]]
            for bad, message in ((rows[:-1], "incomplete manifest"),
                                 (changed, "expected complete agreement")):
                with path.open("w", newline="") as f:
                    for line in header:
                        print("# " + line, file=f)
                    writer = csv.DictWriter(f, fieldnames=fields)
                    writer.writeheader()
                    writer.writerows(bad)
                proc = _run_gen_numbers(["--results-dir", str(results), "--out", tmp])
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("checker_solvers.csv: " + message, proc.stderr)

    def test_round_trip(self):
        root = ROOT / "bench/results"
        header, fields, rows = _read_csv_with_header(root / "round_trip.csv")
        accepted = [r for r in rows if r["invargent"] == "accepts"]
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        verified = sum(r["round_trip"] == "verified" for r in accepted)
        self.assertEqual(saved["RoundTripVerified"],
                         f"all {verified}" if verified == len(accepted) else
                         f"{verified} of the {len(accepted)}")
        prose = (DOC_DIR / "sec-conclusion.tex").read_text(encoding="utf-8")
        for name in ("Revision", "Verified", "Failures"):
            self.assertIn(r"\NRoundTrip" + name, prose)

        def with_accepted(**cells):
            return [dict(r, **cells) if r is accepted[0] else r for r in rows]

        def with_header(key, value=None):
            kept = [line for line in header if not line.startswith(key + ": ")]
            return kept if value is None else [*kept, f"{key}: {value}"]

        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = Path(tmp) / "results"
            results.mkdir()
            for name in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt",
                         "floor_division.csv"):
                shutil.copy(root / name, results)
            path = results / "round_trip.csv"
            args = ["--results-dir", str(results), "--out", tmp]

            def refuse(message, *, header=header, fields=fields, rows=rows):
                with self.subTest(message=message):
                    path.write_bytes(_serialize_csv(header, fields, rows))
                    proc = _run_gen_numbers(args)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("round_trip.csv: " + message, proc.stderr)
                    self.assertFalse((Path(tmp) / "numbers.tex").exists())

            refuse("incomplete manifest", rows=rows[:-1])
            refuse("incomplete manifest", rows=[])
            refuse("incomplete manifest", header=with_header("programs"))
            refuse("missing or duplicate program", rows=[*rows[:-1], rows[0]])
            refuse("missing columns", fields=[f for f in fields if f != "round_trip"])
            refuse("expected a clean compiler revision", header=with_header("invargent"))
            refuse("must name a full, clean compiler commit",
                   header=with_header("invargent", "f" * 40 + " (uncommitted changes)"))
            refuse("missing '# limits:'", header=with_header("limits"))
            refuse("expected one -verify time limit", header=with_header("limits", "none"))
            refuse("invalid tier or verdict", rows=with_accepted(invargent="killed"))
            refuse("invalid tier or verdict", rows=with_accepted(tier="other"))
            for outcome in ("", "other", "killed"):
                refuse(f"unexpected round_trip {outcome!r}", rows=with_accepted(round_trip=outcome))
            refuse("unexpected round_trip 'verified'",
                   rows=[dict(r, round_trip="verified") for r in rows])
            refuse("no accepted program",
                   rows=[dict(r, invargent="timeout", round_trip="") for r in rows])

            # Only a verified row can also be cut right after its outcome.
            cut = next(r for r in accepted if r["round_trip"] == "verified")
            table = _serialize_csv(header, fields, [*(r for r in rows if r is not cut), cut])
            last = table.rstrip().rsplit(b"\n", 1)[1]
            outcome = last.index(b"verified") + len(b"verified")
            for end in (outcome, len(last) - 1):
                with self.subTest(end=end):
                    path.write_bytes(table[:table.rindex(last) + end])
                    proc = _run_gen_numbers(args)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("round_trip.csv: incomplete row for " + cut["program"],
                                  proc.stderr)

            for outcomes, verified, failures in (
                    (["verified", "timeout", "refuted", "timeout"], "1 of the 4",
                     r" The other 3 fail on the time limit of 123\,s (2) and "
                     "an answer that the checker refutes (1)."),
                    (["verified"] * 4, "all 4", "")):
                with self.subTest(verified=verified):
                    sample = [dict(r, round_trip=o) for r, o in zip(accepted, outcomes)]
                    limited = [f"programs: {len(sample)}" if line.startswith("programs: ") else
                               re.sub("-verify [0-9]+ s", "-verify 123 s", line)
                               for line in header]
                    path.write_bytes(_serialize_csv(limited, fields, sample))
                    proc = _run_gen_numbers(args)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    macros = _parse_tex_macros(
                        (Path(tmp) / "numbers.tex").read_text(encoding="utf-8"))
                    self.assertEqual(macros["RoundTripVerified"], verified)
                    self.assertEqual(macros["RoundTripFailures"], failures)

    def test_mutation_counts(self):
        root = ROOT / "bench/results/mutation"
        _, _, plan = _read_csv_with_header(root / "plan.csv")
        _, _, rows = _read_csv_with_header(root / "results.csv")
        _, _, retry = _read_csv_with_header(root / "annotated.csv")
        baseline = {"original", "excluded"}
        programs = {r["program"] for r in plan if r["edit"] == "original"}
        tested = {r["program"] for r in plan if r["tests"] and int(r["tests"])}
        planned = [r for r in plan if r["edit"] not in baseline]
        for original in (r for r in plan if r["edit"] == "original"):
            selected = [r["edit"] for r in planned if r["program"] == original["program"]]
            for field, kinds in (("guards", {"guard"}), ("literals", {"literal"}),
                                 ("constructors", {"premise", "index"})):
                self.assertEqual(sum(e in kinds for e in selected), min(2, int(original[field])),
                                 (original["program"], field))
        primary = [r for r in rows if r["edit"] not in baseline]
        executed = [r for r in rows + retry if r["edit"] not in baseline and r["runtime"]]
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
        counts = {
            "Originals": len(programs),
            "Programs": len({r["program"] for r in planned}),
            "Sample": len(planned),
            "Accepted": sum(r["verdict"] == "accepted" for r in primary),
            "Timeouts": sum(r["verdict"] == "timeout" for r in primary),
            "Errors": sum(r["verdict"] == "tool_error" for r in primary),
            "FirstRun": sum(bool(r["runtime"]) for r in primary),
            "Retried": sum(r["edit"] not in baseline and bool(r["runtime"]) for r in retry),
            "Unlinked": sum(r["edit"] not in baseline and r["link"] == "failed"
                            for r in rows + retry),
            "Run": len(executed),
            "Tested": sum(r["program"] in tested for r in executed),
            "Assertions": sum(r["runtime"] == "assertion" for r in executed),
            "Other": sum(r["runtime"] == "other" for r in executed),
        }
        for name, count in counts.items():
            self.assertEqual(int(macros["Mutation" + name]), count, name)
        self.assertEqual(counts["Accepted"], counts["Run"] + counts["Unlinked"])
        self.assertTrue(all(r["program"] not in tested for r in rows + retry
                            if r["edit"] not in baseline and r["link"] == "failed"))
        self.assertEqual({r["program"] for r in executed if r["runtime"] == "other"},
                         {"only_guarded_arm"})

    def test_mutation_coverage(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = self._mutation_archive(tmp).parent
            args = ["--root", str(ROOT), "--results-dir", str(results), "--out", tmp]
            for name in ("results.csv", "annotated.csv"):
                path = results / "mutation" / name
                header, cols, rows = _read_csv_with_header(path)

                def refuses(bad, message, case=None):
                    with self.subTest(name=name, case=case or message):
                        for fn in ("numbers.tex", "tables.tex"):
                            (Path(tmp) / fn).unlink(missing_ok=True)
                        path.write_bytes(_serialize_csv(header, cols, bad))
                        proc = _run_gen_numbers(args)
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn("mutation: " + message, proc.stderr)
                        self.assertFalse((Path(tmp) / "numbers.tex").exists())
                        self.assertFalse((Path(tmp) / "tables.tex").exists())

                def changed(target, **fields):
                    return [dict(r, **fields) if r is target else r for r in rows]

                refuses(rows[:-1], "incomplete")
                refuses(rows + rows[-1:], "duplicate")
                refuses(changed(rows[-1], runtime="unknown"), "inconsistent")
                target = next(r for r in rows if r["edit"] == "literal" and r["runtime"] == "ok"
                              and r["program"] != "only_guarded_arm")
                for outcome in ("signal", "timeout"):
                    refuses(changed(target, runtime=outcome), "unreported runtime " + outcome)
                unaccounted = f"unaccounted accepted mutant ({target['program']!r},"
                refuses(changed(target, compile="timeout", link="", runtime=""),
                        unaccounted, case="compile timeout")
                refuses(changed(target, compile="ok", link="timeout", runtime=""),
                        unaccounted, case="link timeout")
                if name == "annotated.csv":
                    refuses(changed(target, compile="failed", link="", runtime=""),
                            unaccounted, case="retry compile failed")
                    refuses(changed(target, verdict="search_failure",
                                    compile="", link="", runtime=""),
                            unaccounted, case="retry search failure")
                match = 'Fatal error: exception Match_failure("case.ml", 6, 4)'
                refuses(changed(target, runtime="other", detail=match),
                        "expected Match_failure in only_guarded_arm")
                if name == "results.csv":
                    failures = [r for r in rows if r["program"] == "only_guarded_arm"
                                and r["runtime"] == "other"]
                    original = next(r for r in failures if r["edit"] == "original")
                    mutant = next(r for r in failures if r["edit"] != "original")
                    wrong = 'Fatal error: exception Failure("Match_failure")'
                    refuses(changed(mutant, detail=wrong), "expected Match_failure in")
                    refuses(changed(mutant, detail=match + "\n" + wrong), "expected Match_failure in")
                    refuses(changed(original, detail=wrong), "expected Match_failure on the original")
                    refuses(changed(original, runtime="ok"),
                            "expected Match_failure on the original")
                    refuses([dict(r, runtime="ok", detail="") if r in failures and r != original
                             else r for r in rows], "no mutant reproduced")

                old = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
                if name == "results.csv":
                    # A failed primary link moves a mutant from Run to Unlinked.
                    path.write_bytes(_serialize_csv(
                        header, cols, changed(target, link="failed", runtime="")))
                    proc = _run_gen_numbers(args)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text())
                    self.assertEqual(int(updated["MutationAccepted"]),
                                     int(old["MutationAccepted"]))
                    self.assertEqual(int(updated["MutationFirstRun"]),
                                     int(old["MutationFirstRun"]) - 1)
                    self.assertEqual(int(updated["MutationRetried"]),
                                     int(old["MutationRetried"]))
                    self.assertEqual(int(updated["MutationRun"]),
                                     int(old["MutationRun"]) - 1)
                    self.assertEqual(int(updated["MutationUnlinked"]),
                                     int(old["MutationUnlinked"]) + 1)

                # A failed assertion in either run must change the paper's count.
                target["runtime"] = "assertion"
                path.write_bytes(_serialize_csv(header, cols, rows))
                proc = _run_gen_numbers(args)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text())
                self.assertEqual(int(updated["MutationAssertions"]),
                                 int(old["MutationAssertions"]) + 1)
                shutil.copy(ROOT / "bench/results/mutation" / name, path)

    def _mutation_archive(self, tmp):
        """Copy the archived study under tmp for the generator and --report."""
        results = Path(tmp) / "results"
        shutil.copytree(ROOT / "bench/results/mutation", results / "mutation",
                        copy_function=shutil.copyfile)
        for table in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt",
                      "floor_division.csv"):
            shutil.copyfile(ROOT / "bench/results" / table, results / table)
        # --report joins the study to the evaluation it sampled, which only Git
        # history keeps. The plan holds every cell the join compares.
        _, _, plan = _read_csv_with_header(results / "mutation/plan.csv")
        (Path(tmp) / "evaluation.csv").write_bytes(_serialize_csv(
            ["invargent: " + "a" * 40, "compiler_sha256: " + "a" * 64],
            ["program", "tier", "invargent", "flags", "fixture_sha256"],
            [dict(r, tier="sprint",
                  invargent="accepts" if r["edit"] == "original" else "rejects")
             for r in plan if r["edit"] in ("original", "excluded")]))
        return results / "mutation"

    def _run_mutation_tools(self, tmp):
        """Run the generator and --report on the copy _mutation_archive made."""
        for fn in ("numbers.tex", "tables.tex"):
            (Path(tmp) / fn).unlink(missing_ok=True)
        results = Path(tmp) / "results"
        gen = _run_gen_numbers(
            ["--root", str(ROOT), "--results-dir", str(results), "--out", tmp])
        report = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bench/mutation_study.py"), "--report",
             "--evaluation", str(Path(tmp) / "evaluation.csv"),
             "--mutation-dir", str(results / "mutation")],
            capture_output=True, text=True, timeout=60)
        return gen, report

    def _mutation_counts_agree(self, tmp):
        """Return the generator's macros after comparing them with --report."""
        gen, report = self._run_mutation_tools(tmp)
        self.assertEqual(gen.returncode, 0, gen.stderr)
        self.assertEqual(report.returncode, 0, report.stderr)
        macros = {k: v for k, v in _parse_tex_macros(
            (Path(tmp) / "numbers.tex").read_text(encoding="utf-8")).items()
            if k.startswith("Mutation")}
        total = next(line for line in report.stdout.splitlines()
                     if line.startswith("| Total |"))
        originals, _, sample, accepted, unlinked = map(int, total.strip("| ").split(" | ")[1:])
        self.assertEqual(
            [originals, sample, accepted, unlinked],
            [int(macros["Mutation" + name])
             for name in ("Originals", "Sample", "Accepted", "Unlinked")])
        self.assertEqual(int(macros["MutationAccepted"]),
                         int(macros["MutationRun"]) + int(macros["MutationUnlinked"]))
        return macros

    def test_mutation_baseline_tool_error(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            path = self._mutation_archive(tmp) / "results.csv"
            old = self._mutation_counts_agree(tmp)
            header, cols, rows = _read_csv_with_header(path)

            def fail_with_tool_error(target):
                path.write_bytes(_serialize_csv(header, cols, [
                    dict(r, verdict="tool_error", compile="", link="", runtime="")
                    if r is target else r for r in rows]))

            for edit in ("original", "excluded"):
                with self.subTest(edit=edit):
                    target = next(r for r in rows if r["edit"] == edit
                                  and r["compile"] != "failed"
                                  and r["program"] != "only_guarded_arm")
                    fail_with_tool_error(target)
                    for proc in self._run_mutation_tools(tmp):
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn(
                            f"inconsistent stages for ({target['program']!r}, {edit!r}",
                            proc.stderr)
            with self.subTest(edit="mutant"):
                fail_with_tool_error(next(
                    r for r in rows if r["edit"] == "guard"
                    and r["verdict"] == "search_failure"))
                new = self._mutation_counts_agree(tmp)
                self.assertEqual(new, dict(
                    old, MutationErrors=str(int(old["MutationErrors"]) + 1)))

    def test_mutation_unaccounted_mutant(self):
        # --report must not pass a study that the paper's numbers then refuse.
        unstarted = dict(compile="", link="", runtime="")
        endings = {
            "retry timeout": dict(verdict="timeout", **unstarted),
            "retry tool error": dict(verdict="tool_error", **unstarted),
            "retry refused": dict(verdict="search_failure", **unstarted),
            "retry compile failed": dict(compile="failed", link="", runtime=""),
            "retry compile timeout": dict(compile="timeout", link="", runtime=""),
            "retry link timeout": dict(link="timeout", runtime=""),
        }
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            path = self._mutation_archive(tmp) / "annotated.csv"
            header, cols, rows = _read_csv_with_header(path)

            def end(edit, fields):
                target = next(r for r in rows if r["edit"] == edit)
                path.write_bytes(_serialize_csv(
                    header, cols, [dict(r, **fields) if r is target else r for r in rows]))
                return target

            for case, fields in endings.items():
                with self.subTest(case=case):
                    target = end("literal", fields)
                    for proc in self._run_mutation_tools(tmp):
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn(f"unaccounted accepted mutant ({target['program']!r}, "
                                      "'literal'", proc.stderr)
            with self.subTest(case="an original's retry"):
                end("original", endings["retry timeout"])
                self._mutation_counts_agree(tmp)

    def test_mutation_link_failure_after_retry(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            path = self._mutation_archive(tmp) / "annotated.csv"
            old = self._mutation_counts_agree(tmp)
            header, cols, rows = _read_csv_with_header(path)
            target = next(r for r in rows if r["edit"] == "literal")
            target.update(link="failed", runtime="")
            path.write_bytes(_serialize_csv(header, cols, rows))
            new = self._mutation_counts_agree(tmp)
            moved = {name: int(new[name]) - int(old[name])
                     for name in ("MutationAccepted", "MutationFirstRun", "MutationRetried",
                                  "MutationRun", "MutationUnlinked")}
            self.assertEqual(moved, {
                "MutationAccepted": 0, "MutationFirstRun": 0, "MutationRetried": -1,
                "MutationRun": -1, "MutationUnlinked": 1})

    def test_mutation_empty_retry(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            mutation = self._mutation_archive(tmp)
            old = self._mutation_counts_agree(tmp)
            tables = {name: _read_csv_with_header(mutation / name)
                      for name in ("plan.csv", "results.csv", "annotated.csv")}

            def empty(name):
                header, cols, _ = tables[name]
                (mutation / name).write_bytes(_serialize_csv(header, cols, []))

            def refuses(message):
                gen, report = self._run_mutation_tools(tmp)
                self.assertNotEqual(gen.returncode, 0)
                self.assertIn("mutation: " + message, gen.stderr)
                self.assertFalse((Path(tmp) / "numbers.tex").exists())
                self.assertNotEqual(report.returncode, 0)

            with self.subTest("the primary run has failed compilations"):
                empty("annotated.csv")
                refuses("incomplete or unexpected rows in annotated.csv")
            with self.subTest("every export compiled"):
                header, cols, rows = tables["results.csv"]
                (mutation / "results.csv").write_bytes(_serialize_csv(header, cols, [
                    dict(r, compile="ok", link="ok", runtime="ok", detail="")
                    if r["compile"] == "failed" else r for r in rows]))
                self.assertEqual(self._mutation_counts_agree(tmp), dict(
                    old, MutationRetried="0", MutationFirstRun=old["MutationRun"]))
            with self.subTest("annotated.csv ends before its columns"):
                path = mutation / "annotated.csv"
                path.write_bytes(b"".join(
                    line for line in path.read_bytes().splitlines(keepends=True)
                    if line.startswith(b"#")))
                refuses("missing columns in annotated.csv")
            with self.subTest("results.csv"):
                empty("annotated.csv")
                empty("results.csv")
                refuses("incomplete or unexpected rows in results.csv")
            with self.subTest("plan.csv"):
                empty("plan.csv")
                refuses("invalid plan")

    def test_search_fault_counts(self):
        root = ROOT / "bench/results/search_faults"
        with (root / "manifest.tsv").open(encoding="utf-8") as f:
            faults = list(csv.DictReader(f, delimiter="\t"))
        _, _, ab_rows = _read_csv_with_header(root / "ablation_other_type.csv")
        _, _, ab_src = _read_csv_with_header(ROOT / "bench/results/ablation.csv")
        ab_header, _, _ = _read_csv_with_header(root / "ablation_other_type.csv")
        ab_sha = hashlib.sha256((ROOT / "bench/results/ablation.csv").read_bytes()).hexdigest()
        self.assertIn(f"ablation_sha256: {ab_sha}", ab_header)
        self.assertEqual(
            [(r["program"], r["strategy"]) for r in ab_rows],
            [(r["program"], r["strategy"]) for r in ab_src if r["outcome"] == "other type"],
        )
        _, _, base_rows = _read_csv_with_header(root / "baseline.csv")
        _, _, main_rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        self.assertCountEqual(
            [(r["program"], r["fixture_sha256"], r["flags"].split()) for r in base_rows],
            [(r["program"], r["fixture_sha256"], gen_numbers.search_flags(r)) for r in main_rows],
        )
        _, _, rows = _read_csv_with_header(root / "results.csv")
        _, _, retry = _read_csv_with_header(root / "annotated.csv")
        changed = [r for r in rows if r["answer_differs"] == "yes"]
        lost = [r for r in rows if r["diff_kind"] == "lost"]
        retry_by_key = {(r["fault"], r["program"]): r for r in retry}
        accepted = [r for r in changed if r["on_verdict"] == "accepted"]
        eff = [retry_by_key.get((r["fault"], r["program"]), r) for r in accepted]
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        expected_ab = {
            "Cells": len(ab_rows),
            "Programs": len({r["program"] for r in ab_rows}),
            "Refused": sum(r["on_verdict"] in ("refuted", "undecided") for r in ab_rows),
            "Accepted": sum(r["on_verdict"] == "accepted" for r in ab_rows),
            "Run": sum(bool(r["runtime"]) for r in ab_rows),
            "Unlinked": sum(r["link"] == "failed" for r in ab_rows),
            "Assertions": sum(r["runtime"] == "assertion" for r in ab_rows),
        }
        for name, count in expected_ab.items():
            self.assertEqual(int(macros["AblationOther" + name]), count, name)
        expected_sf = {
            "Programs": len(base_rows),
            "Count": len(faults),
            "Changed": len(changed),
            "ChangedPrograms": len({r["program"] for r in changed}),
            "AffectedPrograms": len({r["program"] for r in changed} | {r["program"] for r in lost}),
            "Lost": len(lost),
            "LostSearchFail": sum(r["off_verdict"] == "search_failure" for r in lost),
            "LostTimeout": sum(r["off_verdict"] == "timeout" for r in lost),
            "ChangedSig": sum(r["diff_kind"] == "sig_changed" for r in changed),
            "ChangedNew": sum(r["diff_kind"] == "new_accept" for r in changed),
            "ChangedMlOnly": sum(r["diff_kind"] == "ml_only" for r in changed),
            "Refused": sum(r["on_verdict"] in ("refuted", "undecided") for r in changed),
            "Refuted": sum(r["on_verdict"] == "refuted" for r in changed),
            "Undecided": sum(r["on_verdict"] == "undecided" for r in changed),
            "CliRecovered": sum(
                r["on_verdict"] in ("refuted", "undecided")
                and r["cli_verdict"] in ("accepted_same", "accepted_other")
                for r in changed
            ),
            "Accepted": len(accepted),
            "Run": sum(bool(r["runtime"]) for r in eff),
            "Retried": sum(bool(r["runtime"]) for r in retry),
            "Unlinked": sum(r["link"] == "failed" for r in eff),
            "Assertions": sum(r["runtime"] == "assertion" for r in eff),
        }
        for name, count in expected_sf.items():
            self.assertEqual(int(macros["SearchFault" + name]), count, name)
        self.assertEqual(expected_sf["Changed"], expected_sf["Refused"] + expected_sf["Accepted"])
        self.assertEqual(expected_sf["Accepted"], expected_sf["Run"] + expected_sf["Unlinked"])
        self.assertEqual(expected_sf["Lost"], expected_sf["LostSearchFail"] + expected_sf["LostTimeout"])
        self.assertGreater(expected_sf["Lost"], 0)
        self.assertGreater(expected_sf["AffectedPrograms"], expected_sf["ChangedPrograms"])
        self.assertLess(expected_sf["ChangedPrograms"], expected_sf["Changed"])
        prose = (DOC_DIR / "sec-checker.tex").read_text(encoding="utf-8")
        self.assertNotIn(r"\pending{", prose)
        for macro in (
            "AblationOtherCells", "AblationOtherRefused", "AblationOtherAccepted",
            "AblationOtherRun", "AblationOtherAssertions",
            "SearchFaultPrograms", "SearchFaultCount", "SearchFaultChanged",
            "SearchFaultChangedPrograms", "SearchFaultAffectedPrograms",
            "SearchFaultLost", "SearchFaultLostSearchFail", "SearchFaultLostTimeout",
            "SearchFaultRefused", "SearchFaultAccepted", "SearchFaultRun",
            "SearchFaultAssertions",
        ):
            self.assertIn(r"\N" + macro, prose)
        self.assertIn(r"\SearchFaultsTable", prose)
        appendix = (DOC_DIR / "appendix.tex").read_text(encoding="utf-8")
        self.assertNotIn("Faults in the search", appendix)

    def test_search_fault_coverage(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            results = Path(tmp) / "results"
            shutil.copytree(ROOT / "bench/results/search_faults", results / "search_faults",
                            copy_function=shutil.copyfile)
            shutil.copytree(ROOT / "bench/results/mutation", results / "mutation",
                            copy_function=shutil.copyfile)
            for table in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt",
                          "floor_division.csv"):
                shutil.copy(ROOT / "bench/results" / table, results)
            args = ["--root", str(ROOT), "--results-dir", str(results), "--out", tmp]

            sf_dir = results / "search_faults"
            res_path = sf_dir / "results.csv"
            ann_path = sf_dir / "annotated.csv"
            ab_path = sf_dir / "ablation_other_type.csv"
            res_header, res_cols, res_rows = _read_csv_with_header(res_path)
            ann_header, ann_cols, ann_rows = _read_csv_with_header(ann_path)
            ab_header, ab_cols, ab_rows = _read_csv_with_header(ab_path)

            def rewrite_results(new_rows):
                raw = _serialize_csv(res_header, res_cols, new_rows)
                res_path.write_bytes(raw)
                digest = hashlib.sha256(raw).hexdigest()
                new_ann_h = [
                    f"results_sha256: {digest}" if h.startswith("results_sha256:") else h
                    for h in ann_header
                ]
                ann_path.write_bytes(_serialize_csv(new_ann_h, ann_cols, ann_rows))

            def refuses(message):
                proc = _run_gen_numbers(args)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("search_faults: " + message, proc.stderr)

            def restore():
                shutil.copyfile(ROOT / "bench/results/search_faults/results.csv", res_path)
                shutil.copyfile(ROOT / "bench/results/search_faults/annotated.csv", ann_path)
                shutil.copyfile(ROOT / "bench/results/search_faults/ablation_other_type.csv", ab_path)

            # Missing row, duplicate row, stale annotated digest, bad diff classification,
            # unexpected export on refused row, unreported terminal stages.
            rewrite_results(res_rows[:-1])
            refuses("incomplete or unexpected rows")
            rewrite_results(res_rows + res_rows[-1:])
            refuses("duplicate row")
            restore()
            res_path.write_bytes(res_path.read_bytes() + b"\n")
            refuses("wrong provenance in annotated.csv")
            restore()
            changed_ref = next(r for r in res_rows if r["answer_differs"] == "yes" and r["on_verdict"] == "refuted")
            rewrite_results([dict(r, answer_differs="no") if r is changed_ref else r for r in res_rows])
            refuses("diff classification mismatch")
            rewrite_results([dict(r, compile="ok") if r is changed_ref else r for r in res_rows])
            refuses("unexpected export stage on refused row")
            target = next(r for r in res_rows if r["answer_differs"] == "yes" and r["runtime"] == "ok")
            for fields, msg in (
                ({"runtime": "signal"}, "unreported terminal stage"),
                ({"runtime": "timeout"}, "unreported terminal stage"),
                ({"runtime": "other"}, "unreported terminal stage"),
                ({"compile": "timeout", "link": "", "runtime": ""}, "unreported terminal stage"),
                ({"link": "timeout", "runtime": ""}, "unreported terminal stage"),
            ):
                rewrite_results([dict(r, **fields) if r is target else r for r in res_rows])
                refuses(msg)
            restore()

            # Positive sensitivity control: an assertion failure increments SearchFaultAssertions by 1.
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            old = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text(encoding="utf-8"))
            rewrite_results([dict(r, runtime="assertion") if r is target else r for r in res_rows])
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(int(updated["SearchFaultAssertions"]), int(old["SearchFaultAssertions"]) + 1)
            restore()

            # Lost-row classification and sensitivity controls.
            lost_sf = next(r for r in res_rows if r["diff_kind"] == "lost" and r["off_verdict"] == "search_failure")
            rewrite_results([dict(r, off_verdict="tool_error") if r is lost_sf else r for r in res_rows])
            refuses("unreported lost off_verdict")
            rewrite_results([dict(r, off_verdict="timeout") if r is lost_sf else r for r in res_rows])
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(int(updated["SearchFaultLostSearchFail"]), int(old["SearchFaultLostSearchFail"]) - 1)
            self.assertEqual(int(updated["SearchFaultLostTimeout"]), int(old["SearchFaultLostTimeout"]) + 1)
            restore()

            # Ablation first-row provenance, coverage, signature, terminal-stage, and sensitivity controls.
            ab_ok = next(r for r in ab_rows if r["runtime"] == "ok")
            for bad_key in ("ablation_sha256", "compiler_sha256", "main_sha256"):
                bad_ab_h = [
                    f"{bad_key}: {'0' * 64}" if h.startswith(f"{bad_key}:") else h
                    for h in ab_header
                ]
                ab_path.write_bytes(_serialize_csv(bad_ab_h, ab_cols, ab_rows))
                refuses("wrong provenance in ablation_other_type.csv")
            missing_comp_h = [h for h in ab_header if not h.startswith("compiler_sha256:")]
            ab_path.write_bytes(_serialize_csv(missing_comp_h, ab_cols, ab_rows))
            refuses("wrong provenance in ablation_other_type.csv")
            dup_comp_h = ab_header + [next(h for h in ab_header if h.startswith("compiler_sha256:"))]
            ab_path.write_bytes(_serialize_csv(dup_comp_h, ab_cols, ab_rows))
            proc = _run_gen_numbers(args)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("duplicate provenance header key 'compiler_sha256'", proc.stderr)
            ab_path.write_bytes(_serialize_csv(ab_header, ab_cols, ab_rows[:-1]))
            refuses("ablation_other_type.csv does not cover all 'other type' rows")
            ab_path.write_bytes(_serialize_csv(
                ab_header, ab_cols,
                [dict(r, default_sig_sha256="0" * 64) if r is ab_ok else r for r in ab_rows],
            ))
            refuses("ablation default_sig_sha256 disagrees with baseline")
            ab_path.write_bytes(_serialize_csv(
                ab_header, ab_cols,
                [dict(r, off_sig_sha256=r["default_sig_sha256"]) if r is ab_ok else r for r in ab_rows],
            ))
            refuses("invalid ablation recheck row")
            for fields in (
                {"runtime": "signal"},
                {"compile": "timeout", "link": "", "runtime": ""},
                {"link": "timeout", "runtime": ""},
            ):
                ab_path.write_bytes(_serialize_csv(
                    ab_header, ab_cols,
                    [dict(r, **fields) if r is ab_ok else r for r in ab_rows],
                ))
                refuses("unreported ablation terminal stage")
            ab_path.write_bytes(_serialize_csv(
                ab_header, ab_cols,
                [dict(r, runtime="assertion") if r is ab_ok else r for r in ab_rows],
            ))
            proc = _run_gen_numbers(args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            updated = _parse_tex_macros((Path(tmp) / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(int(updated["AblationOtherAssertions"]), int(old["AblationOtherAssertions"]) + 1)
            restore()

    def test_reads_results_dir(self):
        # --results-dir replaces <root>/bench/results, which this root lacks;
        # the manifests still come from <root>/bench, and generated TeX matches
        # the committed files byte for byte.
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-results-dir-", dir=_temp_parent()
        ) as tmp:
            root = Path(tmp) / "root"
            results_dir = Path(tmp) / "elsewhere"
            (root / "bench").mkdir(parents=True)
            create_floor_placeholders(root)
            results_dir.mkdir()
            for name in ("dsolve.tsv", "liquidhaskell.tsv"):
                shutil.copy(ROOT / "bench" / name, root / "bench" / name)
            shutil.copytree(ROOT / "bench/results/mutation", results_dir / "mutation")
            shutil.copytree(ROOT / "bench/results/search_faults", results_dir / "search_faults")
            for name in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt",
                         "floor_division.csv", "invariant_retries.csv", "pre_witness.csv",
                         "checker_solvers.csv", "round_trip.csv", "cross_host.json",
                         "quantified_queries.csv", "witness_queries.csv", "default_search.csv",
                         "query_times.csv"):
                shutil.copy(ROOT / "bench" / "results" / name, results_dir / name)
            out_dir = Path(tmp) / "out"
            out_dir.mkdir()
            proc = _run_gen_numbers(
                ["--root", str(root), "--results-dir", str(results_dir),
                 "--out", str(out_dir)]
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fn in ("numbers.tex", "tables.tex"):
                self.assertEqual(
                    (out_dir / fn).read_bytes(),
                    (DOC_DIR / fn).read_bytes(),
                    f"{fn}\n{proc.stderr}",
                )
            # A fresh evaluation contains neither the historical baseline
            # nor a replay or cross-host comparison of its own.
            (results_dir / "mutation").rename(Path(tmp) / "archived-mutation")
            (results_dir / "search_faults").rename(Path(tmp) / "archived-search-faults")
            (results_dir / "pre_witness.csv").unlink()
            (results_dir / "witness_queries.csv").unlink()
            (results_dir / "round_trip.csv").unlink()
            (results_dir / "invariant_retries.csv").unlink()
            for name in ("quantified_queries.csv", "default_search.csv", "query_times.csv"):
                (results_dir / name).unlink()
            (results_dir / "cross_host.json").unlink()
            proc = _run_gen_numbers(
                ["--root", str(ROOT), "--results-dir", str(results_dir), "--out", str(out_dir)])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros["InvariantPrograms"], r"\tbd{}")
            for name in ("CheckerQuantFreePrograms", "DefaultTimeouts", "QueryOtherTime"):
                self.assertEqual(macros[name], r"\tbd{}", name)
            self.assertEqual(macros["CrossHostPairedRows"], r"\tbd{}")
            self.assertEqual(macros["CrossHostManifestTiming"], r"\tbd{}")
            self.assertEqual(macros["PreWitnessUndecided"], "14")
            saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
            self.assertEqual(macros["WitnessPrograms"], saved["WitnessPrograms"])
            self.assertEqual(macros["MutationSample"], saved["MutationSample"])
            self.assertEqual(macros["SearchFaultChanged"], saved["SearchFaultChanged"])
            self.assertEqual(macros["RoundTripVerified"], saved["RoundTripVerified"])

            empty_out = Path(tmp) / "out-empty-results-dir"
            empty_out.mkdir()
            empty_proc = _run_gen_numbers(
                ["--root", str(ROOT), "--results-dir", "", "--out", str(empty_out)]
            )
            self.assertNotEqual(empty_proc.returncode, 0)
            self.assertIn("--results-dir", empty_proc.stderr)
            self.assertEqual(list(empty_out.iterdir()), [])

    def test_accepts_provenance_header_in_results_csv(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-gen-numbers-", dir=_temp_parent()
        ) as tmp:
            raw_csv = (
                b"# z3: Z3 version 5.4.1 - 64 bit\n"
                b"# box: test-box\n"
                + (ROOT / "bench" / "results" / "results.csv").read_bytes()
            )
            proc, out_dir = _run_gen_numbers_on_raw(tmp, raw_csv)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fn in ("numbers.tex", "tables.tex"):
                expected = (DOC_DIR / fn).read_text(encoding="utf-8")
                if fn == "numbers.tex":
                    # Adding provenance changes the digest that binds the replay,
                    # and the test helper omits the cross-host summary and the
                    # tables whose rows must match results.csv.
                    saved_macros = _parse_tex_macros(expected)
                    for name in (
                        "InvariantPrograms",
                        "CheckerQueries",
                        "CheckerQuantFreeQueries",
                        "CheckerQuantFreePrograms",
                        "DefaultTimeouts",
                        "DefaultTimeoutList",
                        "QuerySlowestList",
                        "QueryOtherTime",
                        "QueryRepeats",
                        "CrossHostPairedRows",
                        "CrossHostManifestTimed",
                        "CrossHostManifestMedian",
                        "CrossHostManifestMin",
                        "CrossHostManifestMax",
                        "CrossHostManifestTiming",
                    ):
                        expected = expected.replace(
                            r"\N%s}{%s}" % (name, saved_macros[name]),
                            r"\N%s}{\tbd{}}" % name,
                        )
                self.assertEqual((out_dir / fn).read_text(encoding="utf-8"), expected, fn)

    def test_stale_invariant_replay(self):
        original = (ROOT / "bench/results/results.csv").read_bytes()
        changed = original + b"\n"  # One extra byte leaves every CSV row intact.
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_raw(tmp, changed)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros["InvariantPrograms"], r"\tbd{}")
            self.assertIn(f"expected {hashlib.sha256(original).hexdigest()}", proc.stderr)
            self.assertIn(f"actual {hashlib.sha256(changed).hexdigest()}", proc.stderr)
            self.assertIn(
                'python3 -B bench/invariant_replay.py "$scratch" > "$scratch/invariant_retries.csv"',
                proc.stderr)

    def test_invariant_programs(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_results(tmp, label="retry")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros.get("InvariantPrograms"), "3", proc.stderr)
            replay = ROOT / "bench/results/invariant_retries.csv"
            header, cols, rows = _read_csv_with_header(replay)
            self.assertEqual(
                {r["program"]: r["invariant_retries"] for r in rows
                 if r["invariant_retries"] != "0"},
                {"affine_quarters": "1", "constructor_value_bounds": "2", "matrix_flatten": "1"})
            for bad, error in [
                (rows[:-1], "one row per accepted program"),
                (rows + rows[:1], "duplicate program"),
                ([dict(rows[0], invariant_retries="")] + rows[1:], "invalid retry count"),
            ]:
                with self.subTest(error=error):
                    proc, _ = run_gen_numbers_on_results(
                        tmp, invariant_bytes=_serialize_csv(header, cols, bad),
                        root_name=error, env=_resource_warning_env())
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(error, proc.stderr)

    def test_quantifier_counts(self):
        root = ROOT / "bench/results"
        header, cols, rows = _read_csv_with_header(root / "quantified_queries.csv")
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        self.assertEqual(int(saved["CheckerQuantFreePrograms"]),
                         sum(int(r["quantified"]) == 0 for r in rows))
        self.assertEqual(int(saved["CheckerQuantFreeQueries"]),
                         sum(int(r["queries"]) - int(r["quantified"]) for r in rows))
        # The solver comparison counted the same queries in the solver logs.
        _, _, compared = _read_csv_with_header(root / "checker_solvers.csv")
        logged = {r["program"]: int(r["sat"]) + int(r["unsat"]) for r in compared}
        self.assertEqual({r["program"]: int(r["queries"]) for r in rows},
                         {r["program"]: logged[r["program"]] for r in rows})
        self.assertEqual(int(saved["CheckerQueries"]), sum(int(r["queries"]) for r in rows))

        total = f"programs: {len(rows)}"
        shorter = [f"programs: {len(rows) - 1}" if line == total else line for line in header]
        other = ["invargent: " + "0" * 40 if line.startswith("invargent: ") else line
                 for line in header]
        limited = [line.replace("-check_timeout 60000 (60 s)", "-check_timeout 10000 (10 s)")
                   for line in header]
        self.assertNotEqual(limited, header)
        name = rows[0]["program"]
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for i, (head, bad, error) in enumerate((
                    (header, rows[:-1], "expected one row per accepted program"),
                    (shorter, rows[:-1], "expected one row per accepted program"),
                    (shorter, rows, "expected one row per accepted program"),
                    (header, [dict(rows[0], program="absent"), *rows[1:]],
                     "expected one row per accepted program"),
                    (header, rows[:-1] + rows[:1], "missing or duplicate program"),
                    (other, rows, "measured another compiler revision than results.csv"),
                    (limited, rows, "other checker limit than results.csv"),
                    (header, [dict(rows[0], obligations="999"), *rows[1:]],
                     f"obligations of {name} differs from results.csv"),
                    (header, [dict(rows[0], fixture_sha256=""), *rows[1:]],
                     f"fixture_sha256 of {name} differs from results.csv"),
                    (header, [dict(rows[0], quantified="999"), *rows[1:]],
                     f"invalid counts for {name}"),
                    (header, [dict(rows[0], quantified=""), *rows[1:]],
                     f"invalid counts for {name}"))):
                with self.subTest(case=i, error=error):
                    proc, _ = run_gen_numbers_on_results(
                        tmp, quantified_bytes=_serialize_csv(head, cols, bad),
                        root_name=f"root{i}", env=_resource_warning_env())
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("quantified_queries.csv: " + error, proc.stderr)

    def test_default_search(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/default_search.csv")
        _, _, results = _read_csv_with_header(ROOT / "bench/results/results.csv")
        self.assertEqual({r["program"] for r in rows},
                         {r["program"] for r in results if "-auto" in r["flags"].split()})
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        slow = [r["program"] for r in rows if r["outcome"] == "timeout"]
        self.assertEqual(saved["DefaultTimeouts"], str(len(slow)))
        self.assertEqual(saved["DefaultTimeoutList"].replace(r"\_\allowbreak ", "_"),
                         " and ".join(r"\texttt{%s}" % name for name in slow))
        failed = next(r for r in rows if r["outcome"] == "rejects")
        name = failed["program"]
        others = [r for r in rows if r is not failed]
        no_failure = f"{name} neither fails in the search nor times out"
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for i, (bad, error) in enumerate((
                    (others, "expected one row per program with -auto"),
                    ([*others, dict(failed, outcome="accepts", rejection_kind="")], no_failure),
                    ([*others, dict(failed, rejection_kind="parse_error")], no_failure),
                    ([*others, dict(failed, flags="-auto")],
                     f"flags of {name} differs from results.csv"),
                    ([*others, dict(failed, fixture_sha256="")],
                     f"fixture_sha256 of {name} differs from results.csv"),
                    ("InvarGenT 180 s", "other inference limit than results.csv"),
                    ("-check_timeout 60000", "other checker limit than results.csv"))):
                with self.subTest(error=error, case=i):
                    if isinstance(bad, str):  # a limit of the header, made shorter
                        table = _serialize_csv([line.replace(bad, bad.replace("0", "", 1))
                                                for line in header], cols, rows)
                    else:
                        table = _serialize_csv(header, cols, bad)
                    proc, _ = run_gen_numbers_on_results(
                        tmp, default_bytes=table,
                        root_name=f"root{i}", env=_resource_warning_env())
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("default_search.csv: " + error, proc.stderr)

    def test_query_times(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/query_times.csv")
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        times = {r["program"]: sorted(map(float, r["query_ms"].split())) for r in rows}
        self.assertEqual(saved["QueryOtherTime"],
                         r"%d\,ms" % math.ceil(max(ms for t in times.values() for ms in t[:-1])))
        self.assertEqual(saved["QuerySlowestList"].replace(r"\_\allowbreak ", "_"),
                         " and ".join(r"%.1f\,s in \texttt{%s}" % (t[-1] / 1000, name)
                                      for name, t in times.items()))
        self.assertIn("repeats: " + saved["QueryRepeats"], header)
        first, name = rows[0], rows[0]["program"]
        count = int(first["queries"])
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for i, (change, error) in enumerate((
                    ({"program": "affine_tag"}, "expected one row per program with one of"),
                    ({"queries": str(count + 1)}, f"invalid times for {name}"),
                    ({"query_ms": "2000.0"}, f"invalid times for {name}"),
                    ({"query_ms": " ".join(["x"] * count)}, f"invalid times for {name}"),
                    ({"queries": "1", "query_ms": "2000.0"}, f"invalid times for {name}"),
                    ({"flags": "-auto"}, f"flags of {name} differs from results.csv"),
                    ("machine: ", "timed on another machine than results.csv"),
                    ("limits: checker -check_timeout ", "other checker limit than results.csv"),
                    ("repeats: ", "invalid number of repeats"))):
                with self.subTest(error=error, case=i):
                    lines = header
                    if isinstance(change, str):  # a line of the header, changed after this text
                        self.assertTrue(any(line.startswith(change) for line in header))
                        lines = [change + "0" if line.startswith(change) else line
                                 for line in header]
                        change = {}
                    proc, _ = run_gen_numbers_on_results(
                        tmp, times_bytes=_serialize_csv(
                            lines, cols, [dict(first, **change), *rows[1:]]),
                        root_name=f"root{i}", env=_resource_warning_env())
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("query_times.csv: " + error, proc.stderr)

    def test_witness_counts(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/witness_queries.csv")
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        both = [r for r in rows if r["before"] == r["after"] == "accepts"]
        expected = {"Programs": len(both),
                    "Gained": sum(r["before"] != "accepts" == r["after"] for r in rows)}
        for side in ("before", "after"):
            expected["Quantified" + side.title()] = sum(int(r["quantified_" + side]) for r in both)
            expected["QuantFree" + side.title()] = sum(r["quantified_" + side] == "0" for r in both)
        for name, count in expected.items():
            self.assertEqual(saved["Witness" + name], str(count), name)
        self.assertEqual({r["program"] for r in rows},
                         {r["program"] for r in
                          _read_csv_with_header(ROOT / "bench/results/pre_witness.csv")[2]})

        def edit(row, **cells):
            return [dict(r, **cells) if r is row else r for r in rows]
        accepted, name = both[0], both[0]["program"]
        rejected = next(r for r in rows if r["after"] == "rejects")
        programs = "expected the programs of pre_witness.csv"
        shorter = [line.replace(f"programs: {len(rows)}", f"programs: {len(rows) - 1}")
                   for line in header]
        after = next(line for line in header if line.startswith("invargent: "))
        other = [re.sub("^before: .*", after.replace("invargent", "before"), line)
                 for line in header]
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for i, (head, bad, error) in enumerate((
                    (header, rows[:-1], programs),
                    (shorter, rows[:-1], programs),
                    (shorter, rows, programs),
                    (header, edit(accepted, program="absent"), programs),
                    (header, rows[:-1] + rows[:1], "missing or duplicate program"),
                    (other, rows, "expected the merge of the witnesses and its parent"),
                    (header, edit(accepted, after="rejects", queries_after="",
                                  quantified_after=""), f"{name} lost its acceptance"),
                    (header, edit(accepted, quantified_before=""), f"invalid before cells for {name}"),
                    (header, edit(accepted, quantified_after="999"),
                     f"invalid after cells for {name}"),
                    (header, edit(rejected, queries_after="1"),
                     f"invalid after cells for {rejected['program']}"))):
                with self.subTest(case=i, error=error):
                    proc, _ = run_gen_numbers_on_results(
                        tmp, witness_bytes=_serialize_csv(head, cols, bad),
                        root_name=f"root{i}", env=_resource_warning_env())
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("witness_queries.csv: " + error, proc.stderr)

    def test_the_programs_that_the_suite_skipped(self):
        """sec-conclusion.tex gives the results of the five that are in the benchmark set."""
        _, _, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        found = {r["program"]: (r["invargent"], r["rejection_kind"], r["expected_type"],
                                r["annotations"]) for r in rows}
        for name, result in (
                ("binary_plus_harder", ("accepts", "", "yes", "0")),
                ("liquid_bsearch2_harder4", ("accepts", "", "yes", "0")),
                ("liquid_gauss_harder", ("rejects", "search_failure", "", "0")),
                ("liquid_simplex_step_3", ("accepts", "", "no", "0")),
                ("non_pointwise_fd_comp_harder", ("accepts", "", "no", "0"))):
            self.assertEqual(found[name], result, name)
        for name in ("avl_tree_merge3", "liquid_gauss_rowMax", "liquid_simplex_step_4"):
            self.assertNotIn(name, found)

    def test_first_programs(self):
        """No program has left the benchmark set, as sec-eval.tex says."""
        _, _, first = _read_csv_with_header(ROOT / "bench/results/pre_witness.csv")
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        self.assertEqual(saved["FirstPrograms"], str(len(first)))
        self.assertLessEqual({r["program"] for r in first}, {r["program"] for r in rows})
        kept = [r for r in rows if r["program"] != first[0]["program"]]
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, _ = _run_gen_numbers_on_rows(tmp, header, cols, kept)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("a program of the first benchmark set is missing", proc.stderr)

    def test_full_table_checker_columns(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        legacy = [c for c in cols if c not in ("checker_time", "obligations")]
        measured = legacy + ["checker_time", "obligations"]
        for row in rows:
            if row["invargent"] == "accepts" and "-no_check" not in row["flags"].split():
                row.update(checker_time="0.004", obligations="7")
            else:
                row.update(checker_time="", obligations="")
        checked = next(r for r in rows if r["checker_time"])
        checked.update(checker_time="0.000", obligations="0")
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for fields in (legacy, measured):
                proc, out = _run_gen_numbers_on_rows(tmp, header, fields, rows)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                table = (out / "tables.tex").read_text().split(r"\FullTable")[1]
                self.assertEqual(table.count(" & Time & Check & Obl. & Preds & "), 2)
                self.assertEqual(r"\pending" in table, fields == legacy)
                lines = table.split(r"\endfoot")[1].splitlines()
                cells = {line.split(" & ")[0]: line.split(" & ")[6:8]
                         for line in lines if " & " in line}
                for row in rows:
                    expected = ([row["checker_time"], row["obligations"]]
                                if fields == measured and row["checker_time"] else ["--", "--"])
                    name = row["program"].replace("_", r"\_\allowbreak ")
                    self.assertEqual(cells[r"\raggedright\texttt{%s}" % name], expected, name)

            for fields, elapsed, count in ((measured[:-1], "0.004", "7"),
                                           (measured, "0.004s", "7"),
                                           (measured, "0.004", "")):
                checked.update(checker_time=elapsed, obligations=count)
                proc, _ = _run_gen_numbers_on_rows(tmp, header, fields, rows)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("checker_time", proc.stderr)

    def test_checker_cost(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        names = ("CheckerTotalTime", "AllTotalTime", "CheckerMedianTime",
                 "CheckerSlowestList", "CheckerSlowestTime", "CheckerOtherTime")

        # The committed macros restate the committed table.
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text())
        accepted = [r for r in rows if r["invargent"] == "accepts"]
        checks = sorted(float(r["checker_time"]) for r in accepted)
        self.assertEqual(saved["CheckerTotalTime"], "%.1f" % sum(checks))
        self.assertEqual(saved["AllTotalTime"],
                         "%.1f" % sum(float(r["infer_time"]) for r in accepted))
        self.assertEqual(saved["CheckerMedianTime"], "%.3f" % statistics.median(checks))
        self.assertEqual(saved["CheckerSlowestTime"], "%.1f" % sum(checks[-2:]))
        self.assertEqual(saved["CheckerSlowestList"].count(r"\texttt{"), 2)
        self.assertEqual(saved["CheckerOtherTime"], "%.3f" % checks[-3])

        legacy = [c for c in cols if c not in ("checker_time", "obligations")]
        measured = legacy + ["checker_time", "obligations"]
        for row in rows:
            if row["invargent"] == "accepts":
                row.update(infer_time="0.50", checker_time="0.004", obligations="7")
            else:
                # A run that is not accepted enters neither total.
                row.update(infer_time="9.00", checker_time="", obligations="")
        accepted = sorted((r for r in rows if r["invargent"] == "accepts"),
                          key=lambda r: r["program"])
        first, tied, other = accepted[3], accepted[5], accepted[4]
        first.update(infer_time="2.00", checker_time="1.250")
        # Of two equal checks the earlier name is listed.
        tied.update(infer_time="1.00", checker_time="0.750")
        other.update(infer_time="1.00", checker_time="0.750")
        rest = len(accepted) - 3
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_rows(tmp, header, measured, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text())
            self.assertEqual(macros["CheckerTotalTime"], "%.1f" % (2.75 + 0.004 * rest))
            self.assertEqual(macros["AllTotalTime"], "%.1f" % (4 + 0.5 * rest))
            self.assertEqual(macros["CheckerMedianTime"], "0.004")
            self.assertEqual(macros["CheckerSlowestTime"], "2.0")
            self.assertEqual(
                macros["CheckerSlowestList"],
                " and ".join(r"\texttt{%s} (%s\,s)"
                             % (r["program"].replace("_", r"\_\allowbreak "), r["checker_time"])
                             for r in (first, other)))

            # An accepted run without a checker time leaves every figure open.
            proc, out = _run_gen_numbers_on_rows(tmp, header, legacy, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text())
            self.assertEqual({macros[n] for n in names}, {r"\tbd{}"})
            other.update(flags=(other["flags"] + " -no_check").strip(),
                         checker_time="", obligations="")
            proc, out = _run_gen_numbers_on_rows(tmp, header, measured, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text())
            self.assertEqual({macros[n] for n in names}, {r"\tbd{}"})

        prose = "".join((DOC_DIR / f"sec-{name}.tex").read_text() for name in ("eval", "checker"))
        for name in names:
            self.assertIn("\\N" + name, prose)

    def test_auto_rows(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        names = ("SteeredPrograms", "AutoPrograms", "OtherOptionPrograms", "AutoFailedTime")
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        flagged = sum(bool(r["flags"]) for r in rows)
        self.assertEqual(sum(int(macros[n]) for n in names[:3]), flagged)
        # C2 speaks of two tiers, so it must not quote a count over all three.
        c2 = next(line for line in (DOC_DIR / "sec-intro.tex").read_text(encoding="utf-8").splitlines()
                  if line.startswith(r"\item[C2 "))
        self.assertIn(r"\NClaimSteeredPrograms{}", c2)
        self.assertNotIn(r"\NSteeredPrograms", c2)
        self.assertIn(r"\NClaimHints{}", c2)
        self.assertNotIn(r"\NAll", c2)

        # Write out the winning settings, then move two rows to -auto as the
        # evaluator would record them. The published table may have such rows.
        fields = ("auto_settings", "auto_attempt", "auto_failed_time")
        for row in rows:
            row.update(flags=" ".join(gen_numbers.search_flags(row)), **dict.fromkeys(fields, ""))
        chosen = gen_numbers.option_counts(rows)["SteeredPrograms"]
        claimed = [r for r in rows if r["tier"] != "sprint" and r["invargent"] == "accepts"
                   and set(r["flags"].split()) - gen_numbers.OTHER_OPTIONS]
        self.assertLess(len(claimed), chosen)
        moved = [r for r in claimed if r["flags"] == "-prefer_guess"][:2]
        # A Sprint row on -auto with an assertion must leave C2's counts alone.
        sprint = next(r for r in rows if r["program"] == "capped_pair")
        self.assertEqual(sprint["assertion_hints"], "0")
        sprint.update(auto_settings=sprint["flags"], auto_attempt="5", auto_failed_time="0.250",
                      flags="-auto", assertion_hints="1")
        for row in moved:
            row.update(flags="-auto", auto_settings="-prefer_guess", auto_attempt="4",
                       auto_failed_time="0.250")
        cols = [c for c in cols if c not in fields] + [*fields]
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_rows(tmp, header, cols, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual([got[n] for n in names],
                             [str(chosen - 3), "3",
                              macros["OtherOptionPrograms"], "0.8"])
            self.assertEqual([got["ClaimSteeredPrograms"], got["ClaimAutoPrograms"]],
                             [str(len(claimed) - 2), "2"])
            self.assertEqual([got["AllHints"], got["ClaimHints"]],
                             [str(int(macros["AllHints"]) + 1), macros["ClaimHints"]])
            for change, message in (
                    ({"auto_settings": "-prefer_bound_to_local"}, "but -auto won with"),
                    ({"auto_settings": "initial", "auto_attempt": "1"}, "but -auto won with"),
                    ({"auto_settings": "initial"}, "-auto without a recorded winner"),
                    ({"auto_settings": ""}, "-auto without a recorded winner"),
                    ({"auto_attempt": ""}, "-auto without a recorded winner"),
                    ({"auto_failed_time": ""}, "-auto without a recorded winner")):
                saved = dict(moved[0])
                moved[0].update(change)
                with self.subTest(change=change):
                    proc, _ = _run_gen_numbers_on_rows(tmp, header, cols, rows)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(message, proc.stderr)
                moved[0].update(saved)

    def test_results_limits(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        infer = "InvarGenT 37 s per program"
        chc = "each CHC solver 53 s"
        limits = (f"limits: {infer}, checker -check_timeout 1250 ms, "
                  f"Horn answer and model checks 91 s per run, {chc}")
        header = [h for h in header if not h.startswith("limits:")]
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_rows(tmp, header + [limits], cols, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text())
            self.assertEqual(macros["InferLimit"], r"37\,s")
            self.assertEqual(macros["CurrentCheckerLimit"], r"1250\,ms")
            self.assertEqual(macros["ChcLimit"], r"53\,s")
            self.assertIn(r"Solved (\NChcLimit{})", (out / "tables.tex").read_text())

            for field, name in ((infer, "inference"), (chc, "CHC solver")):
                for replacement in ("", field + ", " + field):
                    with self.subTest(field=field, replacement=replacement):
                        bad = limits.replace(field, replacement)
                        proc, _ = _run_gen_numbers_on_rows(tmp, header + [bad], cols, rows)
                        self.assertNotEqual(proc.returncode, 0)
                        self.assertIn(f"results.csv: expected one {name} time limit", proc.stderr)

        prose = (DOC_DIR / "sec-eval.tex").read_text()
        self.assertIn(r"a timeout at \NInferLimit{}", prose)
        self.assertIn(r"\NCurrentCheckerLimit{} per solver query", prose)
        self.assertIn(r"each solver \NChcLimit{} on the exported clauses", prose)
        self.assertIn(r"Each run has a limit of \NChcLimit{}", prose)
        self.assertIn(r"\NCurrentCheckerLimit{} per query", prose)
        self.assertIn(r"\NChcLimit{} per CHC solver run and \NInferLimit{} per compiler run", prose)
        self.assertIn(r"timeout at \NChcLimit{}", (DOC_DIR / "appendix.tex").read_text())

    def test_pre_witness_verdicts(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        _, _, old = _read_csv_with_header(ROOT / "bench/results/pre_witness.csv")
        cohort = {r["program"]: r for r in old if r["checker_verdict"] == "undecided"}
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = _run_gen_numbers_on_rows(tmp, header, cols, rows[::-1])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros.get("PreWitnessUndecided"), "14")
            self.assertEqual(macros.get("PreWitnessOutcomes"), "10 acceptances and 4 search failures")
            self.assertEqual(macros["PreWitnessChanged"], "14")
            self.assertEqual(macros["PreWitnessLimit"], r"10\,s")
            self.assertEqual(macros["CurrentCheckerLimit"], r"60\,s")
            by_name = {r["program"]: r for r in rows}
            tables = (out / "tables.tex").read_text(encoding="utf-8")
            for name, before in cohort.items():
                now = by_name[name]
                self.assertNotEqual(before["fixture_sha256"], now["fixture_sha256"])
                change = "source, flags" if before["flags"] != now["flags"] else "source"
                verdict = now["checker_verdict"] or "search failed"
                self.assertIn(r"\texttt{%s} & %s & %s \\" % (
                    name.replace("_", r"\_"), verdict, change), tables)

            name = "folded_cyclic_value"
            by_name[name]["fixture_sha256"] = cohort[name]["fixture_sha256"]
            by_name[name].update(invargent="checker rejects", checker_verdict="refuted",
                                 checker_time="", obligations="")
            header = [h.replace("60000 (60 s)", "0 (resource limit alone)") for h in header]
            proc, out = _run_gen_numbers_on_rows(tmp, header, cols, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros["CurrentCheckerLimit"], "no time limit")
            self.assertEqual(macros["PreWitnessOutcomes"],
                             "9 acceptances, 1 refutation, and 4 search failures")
            tables = (out / "tables.tex").read_text(encoding="utf-8")
            self.assertIn(r"\texttt{folded\_cyclic\_value} & refuted & flags \\", tables)
            for program, before in cohort.items():
                for field in ("flags", "fixture_sha256"):
                    by_name[program][field] = before[field]
            proc, out = _run_gen_numbers_on_rows(tmp, header, cols, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros["PreWitnessChanged"], "0")
            by_name[name]["checker_verdict"] = ""
            proc, _ = _run_gen_numbers_on_rows(tmp, header, cols, rows)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("invalid checker verdict", proc.stderr)

    def test_horn_solver_names(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            proc, out = run_gen_numbers_on_results(tmp)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros.get("HornSolverNames"), "Spacer, Eldarica, and Golem")
            self.assertEqual(
                macros.get("ToolchainSolverVersions"),
                "Z3 %s, Eldarica %s, and Golem %s"
                % (macros["ZthreeVersion"], macros["EldaricaVersion"], macros["GolemVersion"]),
            )
            self.assertEqual(
                macros.get("HornIntSolversSetup"),
                r"Eldarica~\cite{hojjat2018eldarica} and Golem~\cite{blicha2023golem}"
                " use the integer reading",
            )
            self.assertEqual(
                macros.get("HornIntSolversSolved"),
                f"Eldarica solves {macros['AllEldarica']} and Golem solves {macros['AllGolem']}",
            )
        sec_eval = (DOC_DIR / "sec-eval.tex").read_text(encoding="utf-8")
        self.assertIn(r"\NToolchainSolverVersions{}", sec_eval)
        self.assertIn(r"\NHornIntSolversSetup{}.", sec_eval)
        self.assertIn(r"On the integer reading, \NHornIntSolversSolved{}.", sec_eval)
        self.assertNotIn("Golem", sec_eval)
        self.assertNotIn("blicha2023golem", sec_eval)

    def test_refuses_incomplete_golem_columns(self):
        header, cols, rows = _read_csv_with_header(ROOT / "bench/results/results.csv")
        golem = ("golem", "golem_time", "golem_model")
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as tmp:
            for dropped in [(c,) for c in golem] + [golem[:2], golem[1:], golem[::2]]:
                with self.subTest(dropped=dropped):
                    proc, out_dir = _run_gen_numbers_on_rows(
                        tmp, header, [c for c in cols if c not in dropped], rows,
                        out_name="-".join(dropped))
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(
                        "gen_numbers.py: results.csv has incomplete golem columns "
                        "(missing: %s)" % ", ".join(dropped), proc.stderr)
                    self.assertFalse((out_dir / "numbers.tex").exists())
                    self.assertFalse((out_dir / "tables.tex").exists())

    def test_accepts_archived_schema_without_golem(self):
        header, columns, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        self.assertIn("golem", columns)
        # Keep the current programs and outcomes while replaying the archived
        # solver schema. The provenance test above compares the current TeX.
        archived_columns = [c for c in columns if c != "golem" and not c.startswith("golem_")]
        archived_header = [line for line in header if not line.startswith("golem:")]
        archived_results = _serialize_csv(archived_header, archived_columns, rows)
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-no-golem-", dir=_temp_parent()
        ) as tmp:
            # Leave Golem in entry_any.csv and toolchain.txt to catch clauses
            # drawn from the wrong input instead of results.csv.
            proc, out_dir = _run_gen_numbers_on_raw(tmp, archived_results)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            tables = (out_dir / "tables.tex").read_text(encoding="utf-8")
            self.assertEqual(macros.get("HornSolverNames"), "Spacer and Eldarica")
            self.assertEqual(
                macros.get("ToolchainSolverVersions"),
                "Z3 %s and Eldarica %s" % (macros["ZthreeVersion"], macros["EldaricaVersion"]),
            )
            self.assertEqual(
                macros.get("HornIntSolversSetup"),
                r"Eldarica~\cite{hojjat2018eldarica} uses the integer reading",
            )
            self.assertEqual(
                macros.get("HornIntSolversSolved"),
                f"Eldarica solves {macros['AllEldarica']}",
            )
            for name in ("ToolchainSolverVersions", "HornIntSolversSetup", "HornIntSolversSolved"):
                self.assertNotIn("Golem", macros[name], name)
                self.assertNotIn("blicha2023golem", macros[name], name)
                self.assertNotIn(r"\tbd{}", macros[name], name)
            self.assertEqual(macros["AllGolem"], r"\tbd{}")
            self.assertNotIn("MainGolem", macros)
            self.assertIn(" & Spacer & Spacer (Int) & Eldarica & Any & None ", tables)
            self.assertNotIn(" & Golem", tables)

            # A full archived run omits Golem from results.csv, entry_any.csv,
            # and toolchain.txt alike: every macro expanded in sec-eval.tex must
            # stay defined and omit Golem and \tbd{}.
            ea_header, ea_cols, ea_rows = _read_csv_with_header(
                ROOT / "bench" / "results" / "entry_any.csv"
            )
            ea_no_golem_header = [
                line for line in ea_header if not line.startswith("golem:")
            ]
            ea_no_golem = _serialize_csv(
                ea_no_golem_header, [c for c in ea_cols if "golem" not in c], ea_rows
            )
            tc_lines = (ROOT / "bench" / "results" / "toolchain.txt").read_text(
                encoding="utf-8"
            ).splitlines(keepends=True)
            tc_no_golem = "".join(
                line for line in tc_lines if not line.startswith("golem:")
            ).encode("utf-8")
            archived_cross_host = json.loads(
                (ROOT / "bench" / "results" / "cross_host.json").read_text(encoding="utf-8")
            )
            archived_cross_host["table_sha256"]["results.csv"] = hashlib.sha256(
                archived_results
            ).hexdigest()
            archived_cross_host["table_sha256"]["entry_any.csv"] = hashlib.sha256(
                ea_no_golem
            ).hexdigest()
            proc_full, out_full = _run_gen_numbers_on_results(
                tmp,
                label="full-archived-no-golem",
                results_bytes=archived_results,
                entry_any_bytes=ea_no_golem,
                toolchain_bytes=tc_no_golem,
                cross_host_bytes=(json.dumps(archived_cross_host, indent=2) + "\n").encode("utf-8"),
            )
            self.assertEqual(proc_full.returncode, 0, proc_full.stderr)
            full_macros = _parse_tex_macros(
                (out_full / "numbers.tex").read_text(encoding="utf-8")
            )
            self.assertEqual(
                full_macros["ToolchainSolverVersions"],
                "Z3 %s and Eldarica %s"
                % (full_macros["ZthreeVersion"], full_macros["EldaricaVersion"]),
            )
            self.assertEqual(
                full_macros["HornIntSolversSetup"],
                r"Eldarica~\cite{hojjat2018eldarica} uses the integer reading",
            )
            self.assertEqual(
                full_macros["HornIntSolversSolved"],
                f"Eldarica solves {full_macros['AllEldarica']}",
            )
            sec_eval = (DOC_DIR / "sec-eval.tex").read_text(encoding="utf-8")
            for used in sorted(set(re.findall(r"\\N([A-Z][A-Za-z]*)", sec_eval))):
                self.assertIn(used, full_macros, f"Undefined macro in sec-eval.tex: {used}")
                self.assertNotIn("Golem", full_macros[used], used)
                self.assertNotIn("blicha2023golem", full_macros[used], used)
                self.assertNotIn(r"\tbd{}", full_macros[used], used)

    def test_separates_missing_references_from_signature_mismatches(self):
        header, cols, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        for row in rows:
            row["expected_type"] = "yes" if row["invargent"] == "accepts" else "no"
        accepted = [r for r in rows if r["invargent"] == "accepts"]
        accepted[0]["expected_type"] = "no"
        accepted[1]["expected_type"] = "no target"
        accepted[2]["expected_type"] = "no target"
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-references-", dir=_temp_parent()
        ) as tmp:
            proc, out_dir = _run_gen_numbers_on_rows(tmp, header, cols, rows)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(macros["AllUnexpected"], "1")
            self.assertEqual(macros["AllNoTarget"], "2")

    def test_refuses_invalid_accepted_reference_verdicts(self):
        header, cols, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        accepted = next(r for r in rows if r["invargent"] == "accepts")
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-invalid-reference-", dir=_temp_parent()
        ) as tmp:
            for label, columns, value in (
                ("missing", [c for c in cols if c != "expected_type"], None),
                ("blank", cols, ""),
                ("unknown", cols, "unknown"),
            ):
                with self.subTest(label=label):
                    accepted["expected_type"] = value
                    proc, out_dir = _run_gen_numbers_on_rows(
                        tmp, header, columns, rows, out_name="out-" + label
                    )
                    self.assertEqual(proc.returncode, 1, proc.stderr)
                    self.assertIn(
                        f"{accepted['program']}: invalid expected_type {value!r}",
                        proc.stderr,
                    )
                    self.assertEqual(list(out_dir.iterdir()), [])

    def test_separates_value_restriction_from_search_fails(self):
        # Structural checks on the checked-in TeX files (independent of total
        # benchmark counts, which change on routine reruns).
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        tables = (DOC_DIR / "tables.tex").read_text(encoding="utf-8")
        for tier in ("Dsolve", "Gadt", "Sprint", "All"):
            self.assertEqual(
                int(macros[f"{tier}ValueRestriction"])
                + int(macros[f"{tier}ParseErrors"])
                + int(macros[f"{tier}SearchFails"]),
                int(macros[f"{tier}Rejects"]),
                tier,
            )
            self.assertEqual(
                int(macros[f"{tier}Accepted"])
                + int(macros[f"{tier}Checker"])
                + int(macros[f"{tier}ValueRestriction"])
                + int(macros[f"{tier}ParseErrors"])
                + int(macros[f"{tier}SearchFails"])
                + int(macros[f"{tier}Timeout"]),
                int(macros[f"{tier}Programs"]),
                tier,
            )
        self.assertIn("& Checker rejects & Value restr. & Parse err. & Search fails \\\\", tables)
        tables = tables.replace(r"\allowbreak ", "")
        for prog in ("diverging\\_result", "pointwise\\_zip2\\_harder", "unconstrained\\_result"):
            self.assertIn(
                r"\texttt{%s}" % prog.replace(r"\_", r"\_\allowbreak "),
                macros["ValueRestrictionList"],
            )
            line = next(l for l in tables.splitlines() if r"\texttt{%s} &" % prog in l)
            self.assertIn(" & value restr. & ", line)
        self.assertIn(r"\texttt{liquid\_\allowbreak quicksort}", macros["ParseErrorList"])
        qsort_line = next(l for l in tables.splitlines() if r"\texttt{liquid\_quicksort} &" in l)
        self.assertIn(" & parse error & ", qsort_line)

        # A results.csv without rejection_kind must fail closed (both when
        # detail is still present and when neither classification column is).
        header, cols, base_rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        cols_without_kind = [c for c in cols if c != "rejection_kind"]
        cols_without_kind_or_detail = [c for c in cols_without_kind if c != "detail"]
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-vr-", dir=_temp_parent()
        ) as tmp:
            for label, fieldnames, test_rows in (
                ("missing_rejection_kind_with_detail", cols_without_kind, base_rows),
                ("missing_rejection_kind_and_detail", cols_without_kind_or_detail, base_rows),
                ("header_only_missing_rejection_kind", cols_without_kind, []),
            ):
                with self.subTest(label=label):
                    proc, _ = _run_gen_numbers_on_rows(
                        tmp, header, fieldnames, test_rows, out_name="out-" + label
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn("no 'rejection_kind' column", proc.stderr, label)
                    self.assertIn("rerun bench/evaluate.py", proc.stderr, label)

    def test_entry_any_macros_and_fail_closed_validation(self):
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        header, cols, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "entry_any.csv"
        )
        # Committed TeX macros satisfy tier-sum and partition invariants and
        # agree with direct recomputation from entry_any.csv.
        self.assertEqual(macros["EntryAnySolvers"], "4")
        self.assertEqual(macros["EntryAnyChcTimeoutSec"], "60")
        self.assertEqual(
            macros["EntryAnySolverNames"],
            "Spacer, Spacer on the integer reading, Eldarica, and Golem",
        )
        self.assertIn("Golem", macros["EntryAnySolverSatBreakdown"])
        self.assertEqual(int(macros["EntryAnyAllProblems"]), len(rows))
        self.assertEqual(int(macros["EntryAnyAllProblems"]), int(macros["AllChc"]))
        for metric in (
            "Problems", "Differ", "AnswerStops", "UnsatSome",
            "UnsatAll", "SatChecked", "Undecided",
        ):
            self.assertEqual(
                sum(int(macros[f"EntryAny{tier}{metric}"]) for tier in ("Dsolve", "Gadt", "Sprint")),
                int(macros[f"EntryAnyAll{metric}"]),
                metric,
            )
        self.assertEqual(
            int(macros["EntryAnyAllUnsatSome"])
            + int(macros["EntryAnyAllSatChecked"])
            + int(macros["EntryAnyAllUndecided"]),
            int(macros["EntryAnyAllProblems"]),
        )
        self.assertEqual(
            int(macros["EntryAnyAllDiffer"]),
            sum(r["entries_differ"] == "yes" for r in rows),
        )
        self.assertEqual(
            int(macros["EntryAnyAllUnsatAll"]),
            sum(
                all(r["any_" + s] == "unsat" for s in ("spacer", "spacer_int", "eldarica", "golem"))
                for r in rows
            ),
        )
        self.assertEqual(
            int(macros["EntryAnyAllSatChecked"]),
            sum(
                any(
                    r["any_" + s] == "sat" and r["any_" + s + "_model"] == "passes"
                    for s in ("spacer", "spacer_int", "eldarica", "golem")
                )
                for r in rows
            ),
        )
        self.assertEqual(
            int(macros["EntryAnyUnsatConfirmed"]),
            int(macros["EntryAnyAllUnsatSome"]),
        )
        self.assertGreater(int(macros["EntryAnyMainProblems"]), 0)
        self.assertEqual(
            int(macros["EntryAnyMainUnsatAll"]),
            int(macros["EntryAnyMainProblems"]),
        )

        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-entry-any-", dir=_temp_parent()
        ) as tmp:
            # 1. Mutation test: changing verdicts and models updates macros
            #    faithfully; a sat verdict whose model fails is not counted as
            #    a checked solution, and UnsatAll separates from UnsatSome.
            mutated = [dict(r) for r in rows]
            unsat_row = next(r for r in mutated if r["any_spacer"] == "unsat" and r["tier"] == "dsolve")
            unsat_row["any_spacer"] = "timeout"
            unsat_row["any_spacer_model"] = ""
            sat_row = next(r for r in mutated if r["any_spacer"] == "sat" and r["tier"] == "sprint")
            for s in ("spacer", "spacer_int", "eldarica", "golem"):
                if sat_row["any_" + s] == "sat":
                    sat_row["any_" + s + "_model"] = "fails"
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="mutated", entry_any_bytes=_serialize_csv(header, cols, mutated)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(int(got["EntryAnyAllUnsatSome"]), int(macros["EntryAnyAllUnsatSome"]))
            self.assertEqual(int(got["EntryAnyAllUnsatAll"]), int(macros["EntryAnyAllUnsatAll"]) - 1)
            self.assertEqual(int(got["EntryAnyDsolveUnsatAll"]), int(macros["EntryAnyDsolveUnsatAll"]) - 1)
            self.assertEqual(int(got["EntryAnyAllSatChecked"]), int(macros["EntryAnyAllSatChecked"]) - 1)
            self.assertEqual(int(got["EntryAnyAllSpacerSat"]), int(macros["EntryAnyAllSpacerSat"]) - 1)

            # 2. Archived schema without golem updates solver count, prose list,
            #    sat breakdown, and defines EntryAnyAllGolem* as \tbd{}.
            #    Alternative CHC timeout in `# limits:` propagates to EntryAnyChcTimeoutSec.
            no_golem_cols = [c for c in cols if "golem" not in c]
            alt_limit_header = [
                h.replace("each CHC solver 60 s", "each CHC solver 30 s")
                for h in header
            ]
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="no-golem",
                entry_any_bytes=_serialize_csv(alt_limit_header, no_golem_cols, rows),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_ng = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got_ng["EntryAnySolvers"], "3")
            self.assertEqual(got_ng["EntryAnyChcTimeoutSec"], "30")
            self.assertEqual(
                got_ng["EntryAnySolverNames"],
                "Spacer, Spacer on the integer reading, and Eldarica",
            )
            self.assertNotIn("Golem", got_ng["EntryAnySolverNames"])
            self.assertNotIn("Golem", got_ng["EntryAnySolverSatBreakdown"])
            self.assertEqual(got_ng["EntryAnyAllGolemSat"], r"\tbd{}")
            self.assertEqual(got_ng["EntryAnyAllGolemUnsat"], r"\tbd{}")
            self.assertEqual(got_ng["EntryAnyAllGolemUndecided"], r"\tbd{}")

            # 3. Fail-closed negative controls: none writes numbers.tex or tables.tex.
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="missing-file", drop_files=("entry_any.csv",)
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("entry_any.csv is missing", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            def mutate_first(updates):
                cp = [dict(r) for r in rows]
                cp[0].update(updates)
                return _serialize_csv(header, cols, cp)

            no_cmp_header = [h for h in header if not h.startswith("clause_comparison:")]
            raw_cmp_header = [
                "clause_comparison: raw" if h.startswith("clause_comparison:") else h
                for h in header
            ]
            bad_cmp_header = [
                "clause_comparison: bogus" if h.startswith("clause_comparison:") else h
                for h in header
            ]
            dup_cmp_header = header + ["clause_comparison: alpha-normalized"]
            no_limits_header = [h for h in header if not h.startswith("limits:")]
            bad_limits_header = [
                "limits: InvarGenT 180 s per program" if h.startswith("limits:") else h
                for h in header
            ]
            dup_limits_header = [
                "limits: each CHC solver 60 s, each CHC solver 30 s" if h.startswith("limits:") else h
                for h in header
            ]

            bad_cases = [
                ("missing-clause-cmp", _serialize_csv(no_cmp_header, cols, rows), "clause_comparison is 'raw'"),
                ("raw-clause-cmp", _serialize_csv(raw_cmp_header, cols, rows), "clause_comparison is 'raw'"),
                ("unknown-clause-cmp", _serialize_csv(bad_cmp_header, cols, rows), "unknown clause_comparison mode"),
                ("dup-clause-cmp", _serialize_csv(dup_cmp_header, cols, rows), "duplicate provenance header key 'clause_comparison'"),
                ("missing-limits", _serialize_csv(no_limits_header, cols, rows), "missing '# limits:' provenance header"),
                ("bad-limits", _serialize_csv(bad_limits_header, cols, rows), "lacks 'each CHC solver <N> s'"),
                ("dup-limits", _serialize_csv(dup_limits_header, cols, rows), "entry_any.csv: expected one CHC solver time limit"),
                ("dup-col", _serialize_csv(header, cols + ["entries_differ"], rows), "duplicate CSV columns"),
                ("missing-col", _serialize_csv(header, [c for c in cols if c != "entries_differ"], rows), "has no column for entries_differ"),
                ("partial-golem", _serialize_csv(header, [c for c in cols if c != "any_golem_model"], rows), "incomplete golem columns"),
                ("dup-prog", _serialize_csv(header, cols, rows + [dict(rows[0])]), "duplicate program"),
                ("bad-differ", mutate_first({"entries_differ": "not compared"}), "invalid entries_differ"),
                ("bad-export", mutate_first({"any_export": "fails"}), "unsupported any_export"),
                ("bad-verdict", mutate_first({"any_spacer": "bogus", "any_spacer_model": ""}), "invalid any_spacer"),
                ("sat-blank-model", mutate_first({"any_spacer": "sat", "any_spacer_model": ""}), "invalid any_spacer_model"),
                ("unsat-with-model", mutate_first({"any_spacer": "unsat", "any_spacer_model": "passes"}), "unexpected any_spacer_model"),
                ("truncated-row", _serialize_csv(header, cols, []) + b"foo,sprint\n", "missing 'entries_differ' cell"),
                ("extra-cell", _serialize_csv(header, cols, []) + (",".join(["x"] * (len(cols) + 1)) + "\n").encode("utf-8"), "extra cells"),
            ]
            for label, payload, expected_err in bad_cases:
                with self.subTest(entry_any_bad=label):
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp, label="bad-" + label, entry_any_bytes=payload
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertNotIn("Traceback", proc.stderr, label)
                    self.assertEqual(list(out_dir.iterdir()), [], label)

    def test_ablation_macros_and_fail_closed_validation(self):
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        header, cols, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "ablation.csv"
        )
        # Committed TeX macros satisfy structural and tier-sum invariants.
        for tier in ("Dsolve", "Gadt", "Sprint", "All"):
            self.assertEqual(
                int(macros[f"Ablation{tier}Ablated"])
                + int(macros[f"Ablation{tier}DefaultTimeout"])
                + int(macros[f"Ablation{tier}DefaultKilled"]),
                int(macros[f"Ablation{tier}Programs"]),
                tier,
            )
            self.assertEqual(
                int(macros[f"Ablation{tier}Unchanged"])
                + int(macros[f"Ablation{tier}Changed"]),
                int(macros[f"Ablation{tier}Ablated"]),
                tier,
            )
            self.assertEqual(
                int(macros[f"Ablation{tier}AllOffSameAccepted"])
                + int(macros[f"Ablation{tier}AllOffOtherType"]),
                int(macros[f"Ablation{tier}AllOffAccepted"]),
                tier,
            )
        for metric in (
            "Programs", "DefaultTimeout", "DefaultKilled", "Ablated", "DefaultAccepted",
            "Unchanged", "Changed", "AllOffAccepted", "AllOffSameAccepted",
            "AllOffOtherType", "AllOffNewlyAccepted", "AllOffTimeout",
        ):
            self.assertEqual(
                sum(int(macros[f"Ablation{tier}{metric}"]) for tier in ("Dsolve", "Gadt", "Sprint")),
                int(macros[f"AblationAll{metric}"]),
                metric,
            )
        self.assertEqual(int(macros["AblationAllPrograms"]), int(macros["AllPrograms"]))
        self.assertEqual(
            int(macros["AblationHwbTimeout"])
            + int(macros["AblationAllAllOffTimeout"])
            + int(macros["AblationOtherTimeoutCells"]),
            int(macros["AblationTimeoutCells"]),
        )
        self.assertEqual(
            int(macros["AblationHwbDsolveRejects"])
            + int(macros["AblationHwbDsolveTimeout"])
            + int(macros["AblationHwbDsolveOtherType"]),
            int(macros["AblationHwbDsolveChanged"]),
        )
        self.assertEqual(
            int(macros["AblationStrategiesReached"])
            + int(macros["AblationStrategiesUnreached"]),
            int(macros["AblationStrategies"]),
        )
        self.assertEqual(macros["AblationTimeoutSec"], "180")
        self.assertEqual(
            int(macros["AblationRecheckPasses"]), sum(h.startswith("recheck ") for h in header)
        )
        self.assertIn("after serial rechecking", macros["AblationUnstableSummary"])

        def check_timeout_summary(values):
            self.assertEqual(
                values["AblationTimeoutSummary"],
                rf'{values["AblationInitialTimeoutCells"]} hit the {values["AblationTimeoutSec"]}\,s '
                f'limit initially, and {values["AblationRecheckedTimeoutCells"]} of those time out '
                'again when rerun serially one cell at a time. In the recorded table, '
                f'{values["AblationTimeoutCells"]} non-default cells are recorded as timeouts:',
            )

        check_timeout_summary(macros)
        self.assertIn("Serial rechecking rules out", macros["AblationTimeoutCaveat"])
        expected_rechecked_timeouts = sum(
            r["strategy"] != "none"
            and r["outcome"] == "timeout"
            and r["first_outcome"] == "timeout"
            for r in rows
        )
        self.assertGreater(expected_rechecked_timeouts, 0)
        self.assertEqual(
            int(macros["AblationRecheckedTimeoutCells"]),
            expected_rechecked_timeouts,
        )
        self.assertEqual(
            int(macros["AblationInitialTimeoutCells"]),
            sum(
                r["strategy"] != "none"
                and (
                    r["first_outcome"] == "timeout"
                    or (r["first_outcome"] == "" and r["outcome"] == "timeout")
                )
                for r in rows
            ),
        )
        self.assertEqual(int(macros["AblationInitialUnstableCells"]), 0)
        self.assertEqual(int(macros["AblationUnstableCells"]), 0)
        self.assertEqual(int(macros["AblationKilledCells"]), 0)
        self.assertEqual(int(macros["AblationNonAbductionOutsideSprintChanged"]), 0)
        self.assertEqual(int(macros["AblationStrategiesOutsideSprint"]), 2)
        changes = [r["strategy"] for r in rows if r["outcome"] not in ("same", "killed")
                   and r["strategy"] not in ("none", "all", "no_cycles")]
        self.assertEqual(int(macros["AblationStrategiesSingle"]),
                         sum(changes.count(name) == 1 for name in set(changes)))
        self.assertEqual(
            int(macros["AblationStrategiesOutsideSprint"])
            + int(macros["AblationSprintOnlyStrategies"]),
            int(macros["AblationStrategiesChanged"]),
        )

        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-ablation-", dir=_temp_parent()
        ) as tmp:
            # 1. Pre-recheck ablation.csv (no recheck header, no first_outcome
            #    column) succeeds, omits serial-recheck wording, and updates
            #    AblationTimeoutSec from `# limit:`.
            no_first_cols = [c for c in cols if c != "first_outcome"]
            pre_recheck_header = [
                h.replace("InvarGenT 180 s per run", "InvarGenT 600 s per run")
                for h in header
                if not h.startswith("recheck ")
            ]
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="no-first-outcome",
                ablation_bytes=_serialize_csv(pre_recheck_header, no_first_cols, rows),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_nf = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got_nf["AblationTimeoutSec"], "600")
            self.assertEqual(got_nf["AblationRecheckPasses"], "0")
            self.assertEqual(got_nf["AblationInitialTimeoutCells"], macros["AblationTimeoutCells"])
            self.assertEqual(got_nf["AblationTimeoutCells"], macros["AblationTimeoutCells"])
            self.assertEqual(got_nf["AblationRecheckedTimeoutCells"], "0")
            self.assertNotIn("after serial rechecking", got_nf["AblationUnstableSummary"])
            self.assertIn("no serial recheck was run", got_nf["AblationTimeoutSummary"])
            self.assertNotIn("Serial rechecking", got_nf["AblationTimeoutCaveat"])

            # 2. Isolated timeout transitions: each tested independently so
            #    swapping AblationInitialTimeoutCells and AblationTimeoutCells fails.
            unchanged_sprint = [
                r["program"] for r in rows
                if r["tier"] == "sprint" and r["strategy"] == "all"
                and r["outcome"] == "same" and r["baseline"] == "accepts"
            ]
            (
                killed_prog,
                unstable_final_prog,
                unstable_rechecked_prog,
                timeout_resolved_prog,
                killed_to_timeout_prog,
            ) = unchanged_sprint[:5]

            timeout_resolved_rows = [dict(r) for r in rows]
            for r in timeout_resolved_rows:
                if r["program"] == timeout_resolved_prog and r["strategy"] == "all":
                    r["first_outcome"] = "timeout"
                    r["outcome"] = "rejects"
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="timeout-resolved",
                ablation_bytes=_serialize_csv(header, cols, timeout_resolved_rows),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_tr = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(
                int(got_tr["AblationInitialTimeoutCells"]),
                int(macros["AblationInitialTimeoutCells"]) + 1,
            )
            self.assertEqual(
                int(got_tr["AblationTimeoutCells"]),
                int(macros["AblationTimeoutCells"]),
            )
            self.assertEqual(
                int(got_tr["AblationRecheckedTimeoutCells"]),
                int(macros["AblationRecheckedTimeoutCells"]),
            )

            check_timeout_summary(got_tr)

            killed_to_timeout_rows = [dict(r) for r in rows]
            for r in killed_to_timeout_rows:
                if r["program"] == killed_to_timeout_prog and r["strategy"] == "all":
                    r["first_outcome"] = "killed"
                    r["outcome"] = "timeout"
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="killed-to-timeout",
                ablation_bytes=_serialize_csv(header, cols, killed_to_timeout_rows),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_kt = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            check_timeout_summary(got_kt)
            self.assertEqual(
                int(got_kt["AblationInitialTimeoutCells"]),
                int(macros["AblationInitialTimeoutCells"]),
            )
            self.assertEqual(
                int(got_kt["AblationTimeoutCells"]),
                int(macros["AblationTimeoutCells"]) + 1,
            )
            self.assertEqual(
                int(got_kt["AblationRecheckedTimeoutCells"]),
                int(macros["AblationRecheckedTimeoutCells"]),
            )
            self.assertEqual(
                int(got_kt["AblationHwbTimeout"])
                + int(got_kt["AblationAllAllOffTimeout"])
                + int(got_kt["AblationOtherTimeoutCells"]),
                int(got_kt["AblationTimeoutCells"]),
            )

            # 3. Mutation test: changing a non-abduction DSolve cell, marking
            #    default timeout/killed runs, newly accepted default-reject, and
            #    instability preserved across recheck (unstable -> rejects).
            mutated = [dict(r) for r in rows]
            for r in mutated:
                if r["program"] == "liquid_dotprod" and r["strategy"] == "none":
                    r["detail"] = "reached: branch_packages"
            mutated.append({
                "program": "liquid_dotprod",
                "tier": "dsolve",
                "strategy": "branch_packages",
                "outcome": "rejects",
                "time": "0.01",
                "baseline": "accepts",
                "baseline_time": "0.01",
                "detail": "",
                "budget_hints": "",
                "first_outcome": "",
                "flags": "",
                "fixture_sha256": "",
                "tags": "",
            })
            rejected_sprint = next(
                r["program"] for r in rows
                if r["tier"] == "sprint" and r["strategy"] == "none" and r["outcome"] == "rejects"
            )
            for r in mutated:
                if r["program"] == killed_prog and r["strategy"] == "all":
                    r["outcome"] = "killed"
                elif r["program"] == unstable_final_prog and r["strategy"] == "all":
                    r["outcome"] = "unstable (timeout, then same)"
                    r["first_outcome"] = "unstable (timeout, then rejects)"
                elif r["program"] == unstable_rechecked_prog and r["strategy"] == "all":
                    r["first_outcome"] = "unstable (timeout, then rejects)"
                    r["outcome"] = "rejects"
                elif r["program"] == rejected_sprint and r["strategy"] == "all":
                    r["outcome"] = "accepts"
            gadt_unchanged = [
                r["program"] for r in rows
                if r["tier"] == "gadt" and r["strategy"] == "all" and r["outcome"] == "same"
            ]
            gadt_to, gadt_killed = gadt_unchanged[0], gadt_unchanged[1]
            mutated = [
                r for r in mutated
                if not (r["program"] in (gadt_to, gadt_killed) and r["strategy"] != "none")
            ]
            for r in mutated:
                if r["program"] == gadt_to and r["strategy"] == "none":
                    r["outcome"] = "timeout"
                    r["baseline"] = "timeout"
                    r["detail"] = "reached: unknown"
                elif r["program"] == gadt_killed and r["strategy"] == "none":
                    r["outcome"] = "killed"
                    r["baseline"] = "killed"
                    r["detail"] = "reached: unknown"
            # A single legacy pass still records the initial outcome. Later
            # passes must each attest that they kept it.
            no_recheck_header = [h for h in header if not h.startswith("recheck ")]
            legacy = "recheck (`--recheck`): 1 cell rerun"
            preserving = "recheck (`--recheck`): [preserves first_outcome] 1 cell rerun"
            mixed = no_recheck_header + [legacy, preserving]
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="mutated", ablation_bytes=_serialize_csv(mixed, cols, mutated)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got["AblationRecheckPasses"], "2")
            self.assertEqual(int(got["AblationNonAbductionOutsideSprintChanged"]), 1)
            self.assertEqual(int(got["AblationStrategiesOutsideSprint"]), 3)
            self.assertEqual(int(got["AblationDsolveChanged"]), int(macros["AblationDsolveChanged"]) + 1)
            self.assertEqual(int(got["AblationMainChanged"]), int(macros["AblationMainChanged"]) + 1)
            self.assertIn(r"\texttt{liquid\_\allowbreak dotprod}", got["AblationMainChangedList"])
            self.assertEqual(int(got["AblationGadtDefaultTimeout"]), 1)
            self.assertEqual(int(got["AblationGadtDefaultKilled"]), 1)
            self.assertEqual(int(got["AblationGadtAblated"]), int(macros["AblationGadtAblated"]) - 2)
            # Two cells were initially unstable; one resolved to rejects on recheck.
            self.assertEqual(int(got["AblationInitialUnstableCells"]), 2)
            self.assertEqual(int(got["AblationUnstableCells"]), 1)
            self.assertIn("2 (1 after serial rechecking)", got["AblationUnstableSummary"])
            self.assertEqual(int(got["AblationKilledCells"]), 1)
            # Newly accepted default-reject stays out of AllOffAccepted.
            self.assertEqual(int(got["AblationSprintAllOffNewlyAccepted"]), 1)
            self.assertEqual(int(got["AblationAllAllOffNewlyAccepted"]), 1)
            self.assertEqual(
                int(got["AblationSprintAllOffAccepted"]),
                int(macros["AblationSprintAllOffAccepted"]) - 3,
            )
            # Killed cell is neither unchanged nor changed; the other 3 mutated Sprint cells changed.
            self.assertEqual(int(got["AblationSprintChanged"]), int(macros["AblationSprintChanged"]) + 3)
            self.assertEqual(int(got["AblationSprintUnchanged"]), int(macros["AblationSprintUnchanged"]) - 4)

            # 4. Fail-closed negative controls: none writes numbers.tex or tables.tex.
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="missing-file", drop_files=("ablation.csv",)
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("ablation.csv is missing", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            no_strat_header = [h for h in header if not h.startswith("strategies:")]
            no_mode_header = [h for h in header if not h.startswith("ablation_mode:")]
            dup_mode_header = header + ["ablation_mode: reached"]
            no_flags_header = [h for h in header if not h.startswith("ablation_flags:")]
            checked_flags_header = [
                "ablation_flags: -no_verif -no_ml -reached"
                if h.startswith("ablation_flags:") else h
                for h in header
            ]
            no_limit_header = [h for h in header if not h.startswith("limit:")]
            bad_limit_header = [
                "limit: 4 runs in parallel" if h.startswith("limit:") else h
                for h in header
            ]
            twice_legacy = no_recheck_header + [legacy, legacy]
            full_mode_header = [
                "ablation_mode: full" if h.startswith("ablation_mode:") else h
                for h in header
            ]
            no_none_rows = [r for r in rows if not (r["program"] == rows[0]["program"] and r["strategy"] == "none")]
            no_all_rows = [r for r in rows if not (r["program"] == rows[0]["program"] and r["strategy"] == "all")]
            missing_reached_cell = [
                r for r in rows
                if not (r["program"] == "binary_plus_harder" and r["strategy"] == "fixed_for_retry")
            ]
            unknown_reached_missing_cells = [dict(r) for r in rows]
            for r in unknown_reached_missing_cells:
                if r["program"] == "liquid_dotprod" and r["strategy"] == "none":
                    r["detail"] = "reached: unknown"
            bad_reached = [dict(r) for r in rows]
            bad_reached[0]["detail"] = "reached: bogus_strategy"
            bad_prefix = [dict(r) for r in rows]
            bad_prefix[0]["detail"] = "no prefix"
            bad_baseline = [dict(r) for r in rows]
            non_none_idx = next(i for i, r in enumerate(bad_baseline) if r["strategy"] != "none")
            bad_baseline[non_none_idx]["baseline"] = "rejects" if bad_baseline[non_none_idx]["baseline"] == "accepts" else "accepts"
            bad_flags = [dict(r) for r in rows]
            bad_flags[non_none_idx]["flags"] = "-auto"
            bad_outcome = [dict(r) for r in rows]
            bad_outcome[non_none_idx]["outcome"] = "mystery"
            bad_unstable_same = [dict(r) for r in rows]
            bad_unstable_same[non_none_idx]["outcome"] = "unstable (same, then rejects)"
            bad_unstable_eq = [dict(r) for r in rows]
            bad_unstable_eq[non_none_idx]["outcome"] = "unstable (timeout, then timeout)"
            bad_first = [dict(r) for r in rows]
            bad_first[non_none_idx]["first_outcome"] = "mystery"
            bad_strat = [dict(r) for r in rows]
            bad_strat[non_none_idx]["strategy"] = "bogus_strategy"

            bad_cases = [
                ("missing-strategies-header", _serialize_csv(no_strat_header, cols, rows), "missing '# strategies:' header"),
                ("missing-mode-header", _serialize_csv(no_mode_header, cols, rows), "missing '# ablation_mode:' header"),
                ("dup-mode-header", _serialize_csv(dup_mode_header, cols, rows), "duplicate provenance header key 'ablation_mode'"),
                ("missing-flags-header", _serialize_csv(no_flags_header, cols, rows), "missing '# ablation_flags:' header"),
                ("flags-without-no-check", _serialize_csv(checked_flags_header, cols, rows), "must include '-no_check'"),
                ("missing-limit-header", _serialize_csv(no_limit_header, cols, rows), "missing '# limit:' header"),
                ("bad-limit-header", _serialize_csv(bad_limit_header, cols, rows), "lacks 'InvarGenT <N> s per run'"),
                ("twice-legacy", _serialize_csv(twice_legacy, cols, rows), "found 2 '--recheck' header lines"),
                ("lost-history", _serialize_csv(twice_legacy + [preserving], cols, rows), "may have overwritten first_outcome"),
                ("mixed-no-col", _serialize_csv(mixed, no_first_cols, rows), "'# recheck' header is present without a 'first_outcome' column"),
                ("recheck-header-no-col", _serialize_csv(header, no_first_cols, rows), "'# recheck' header is present without a 'first_outcome' column"),
                ("first-outcome-no-header", _serialize_csv(no_recheck_header, cols, rows), "'first_outcome' column is present without a '# recheck' header"),
                ("full-mode-missing-cells", _serialize_csv(full_mode_header, cols, rows), "missing ablation cells for reached strategies"),
                ("dup-col", _serialize_csv(header, cols + ["outcome"], rows), "duplicate CSV columns"),
                ("missing-col", _serialize_csv(header, [c for c in cols if c != "outcome"], rows), "has no column for outcome"),
                ("dup-pair", _serialize_csv(header, cols, rows + [dict(rows[0])]), "duplicate row for strategy"),
                ("missing-none", _serialize_csv(header, cols, no_none_rows), "has no baseline 'none' row"),
                ("missing-all", _serialize_csv(header, cols, no_all_rows), "missing its 'all' row"),
                ("missing-reached-cell", _serialize_csv(header, cols, missing_reached_cell), "missing ablation cells for reached strategies: fixed_for_retry"),
                ("unknown-reached-missing-cells", _serialize_csv(header, cols, unknown_reached_missing_cells), "missing ablation cells for reached strategies"),
                ("unknown-reached", _serialize_csv(header, cols, bad_reached), "unknown reached strategies"),
                ("missing-reached-prefix", _serialize_csv(header, cols, bad_prefix), "lacks 'reached: ' prefix"),
                ("baseline-mismatch", _serialize_csv(header, cols, bad_baseline), "disagrees with none outcome"),
                ("flags-mismatch", _serialize_csv(header, cols, bad_flags), "disagree with none flags"),
                ("bad-outcome", _serialize_csv(header, cols, bad_outcome), "invalid outcome"),
                ("bad-unstable-same", _serialize_csv(header, cols, bad_unstable_same), "invalid outcome"),
                ("bad-unstable-equal", _serialize_csv(header, cols, bad_unstable_eq), "invalid outcome"),
                ("bad-first-outcome", _serialize_csv(header, cols, bad_first), "invalid first_outcome"),
                ("unknown-strategy", _serialize_csv(header, cols, bad_strat), "unknown strategy"),
                ("truncated-row", _serialize_csv(header, cols, []) + b"foo,sprint,none\n", "missing 'outcome' cell"),
            ]
            for label, payload, expected_err in bad_cases:
                with self.subTest(ablation_bad=label):
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp, label="bad-" + label, ablation_bytes=payload
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertNotIn("Traceback", proc.stderr, label)
                    self.assertEqual(list(out_dir.iterdir()), [], label)

    def test_cross_host_summary(self):
        summary_path = ROOT / "bench" / "results" / "cross_host.json"
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        saved = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        self.assertEqual(saved["CrossHostPairedRows"], str(summary["paired_rows"]))
        manifest_stats = summary["linux_over_mac"]["results"]
        m_count = manifest_stats["count"]
        self.assertEqual(saved["CrossHostManifestTimed"], str(m_count))
        if m_count == 0:
            exp_med = exp_min = exp_max = "--"
            exp_timing = (
                r"No completed manifest run took at least 1\,s on the Mac, "
                "so we report no ratio of Linux to Mac time."
            )
        elif m_count == 1:
            exp_med = exp_min = exp_max = "%.2f" % manifest_stats["median"]
            exp_timing = (
                r"For the 1 completed manifest run taking at least 1\,s on the Mac, "
                "the ratio of Linux to Mac time is %s." % exp_med
            )
        else:
            exp_med = "%.2f" % manifest_stats["median"]
            exp_min = "%.2f" % manifest_stats["min"]
            exp_max = "%.2f" % manifest_stats["max"]
            exp_timing = (
                r"For the %d completed manifest runs taking at least 1\,s on the Mac, "
                "the median ratio of Linux to Mac time is %s (range %s--%s)."
                % (m_count, exp_med, exp_min, exp_max)
            )
        self.assertEqual(saved["CrossHostManifestMedian"], exp_med)
        self.assertEqual(saved["CrossHostManifestMin"], exp_min)
        self.assertEqual(saved["CrossHostManifestMax"], exp_max)
        self.assertEqual(saved["CrossHostManifestTiming"], exp_timing)
        self.assertEqual(
            int(saved["AllPrograms"])
            + int(saved["FloorRuns"])
            + int(saved["EntryAnyAllProblems"])
            + int(saved["AblationAllPrograms"])
            + int(saved["AblationRecordedNondefaultCells"]),
            int(saved["CrossHostPairedRows"]),
        )

        sec_eval = (DOC_DIR / "sec-eval.tex").read_text(encoding="utf-8")
        self.assertIn(r"\NCrossHostPairedRows{}", sec_eval)
        self.assertIn(r"\NAblationRecordedNondefaultCells{}", sec_eval)
        self.assertIn(r"\NCrossHostManifestTiming{}", sec_eval)
        self.assertIsNone(re.search(r"\b[0-9,]+\s+paired rows", sec_eval))
        self.assertNotIn("median ratio of Linux to Mac time", sec_eval)

        sec_checker = (DOC_DIR / "sec-checker.tex").read_text(encoding="utf-8")
        self.assertNotIn(r"14\%", sec_checker)
        self.assertIn(r"\S\ref{sec:eval-checker}", sec_checker)

        res_header, res_cols, res_rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        fl_header, fl_cols, fl_rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "floor_division.csv"
        )
        ab_header, ab_cols, ab_rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "ablation.csv"
        )

        def encode_summary(obj):
            return (json.dumps(obj, indent=2) + "\n").encode("utf-8")

        def make_timeout_row(row):
            timed_out = dict(row)
            timed_out["invargent"] = "timeout"
            timed_out["infer_time"] = "180.00"
            timed_out["checker_time"] = ""
            timed_out["obligations"] = ""
            timed_out["checker_verdict"] = ""
            timed_out["rejection_kind"] = ""
            return timed_out

        with tempfile.TemporaryDirectory(
            prefix="invargent-cross-host-", dir=_temp_parent()
        ) as tmp:
            # 1. Absent summary leaves all CrossHost* macros open.
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="absent", drop_files=("cross_host.json",)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            for name in (
                "CrossHostPairedRows",
                "CrossHostManifestTimed",
                "CrossHostManifestMedian",
                "CrossHostManifestMin",
                "CrossHostManifestMax",
                "CrossHostManifestTiming",
            ):
                self.assertEqual(got[name], r"\tbd{}", name)

            # 2. Empty timing cohort on both manifest and floor tables
            #    (including a 180 s manifest timeout above the 1 s cutoff).
            fast_res = [
                dict(r, infer_time="0.25")
                if r["invargent"] not in ("timeout", "killed") else dict(r)
                for r in res_rows
            ]
            timeout_idx = next(
                i for i, r in enumerate(fast_res)
                if r["invargent"] == "rejects" and r["program"] not in {
                    r2["program"] for r2 in _read_csv_with_header(
                        ROOT / "bench" / "results" / "pre_witness.csv"
                    )[2] if r2["checker_verdict"] == "undecided"
                }
            )
            fast_res[timeout_idx] = make_timeout_row(fast_res[timeout_idx])
            fast_fl = [
                dict(r, time="0.25")
                if r["outcome"] not in ("timeout", "killed") else dict(r)
                for r in fl_rows
            ]
            fast_res_bytes = _serialize_csv(res_header, res_cols, fast_res)
            fast_fl_bytes = _serialize_csv(fl_header, fl_cols, fast_fl)
            empty_summary = copy.deepcopy(summary)
            empty_summary["table_sha256"]["results.csv"] = hashlib.sha256(fast_res_bytes).hexdigest()
            empty_summary["table_sha256"]["floor_division.csv"] = hashlib.sha256(fast_fl_bytes).hexdigest()
            empty_summary["linux_over_mac"]["results"] = {
                "count": 0, "median": None, "min": None, "max": None,
            }
            empty_summary["linux_over_mac"]["floor_division"] = {
                "count": 0, "median": None, "min": None, "max": None,
            }
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="empty-cohort",
                results_bytes=fast_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(empty_summary),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got["CrossHostPairedRows"], str(summary["paired_rows"]))
            self.assertEqual(got["CrossHostManifestTimed"], "0")
            self.assertEqual(got["CrossHostManifestMedian"], "--")
            self.assertEqual(got["CrossHostManifestMin"], "--")
            self.assertEqual(got["CrossHostManifestMax"], "--")
            self.assertEqual(
                got["CrossHostManifestTiming"],
                r"No completed manifest run took at least 1\,s on the Mac, "
                "so we report no ratio of Linux to Mac time.",
            )

            # 3. Singleton timing cohort (with the 180 s timeout still excluded)
            #    formats singular prose without a range.
            single_res = [dict(r) for r in fast_res]
            completed_indices = [
                i for i, r in enumerate(single_res)
                if r["invargent"] not in ("timeout", "killed")
            ]
            single_res[completed_indices[0]]["infer_time"] = "1.50"
            single_res_bytes = _serialize_csv(res_header, res_cols, single_res)
            single_summary = copy.deepcopy(empty_summary)
            single_summary["table_sha256"]["results.csv"] = hashlib.sha256(single_res_bytes).hexdigest()
            single_summary["linux_over_mac"]["results"] = {
                "count": 1, "median": 1.05, "min": 1.05, "max": 1.05,
            }
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="single-cohort",
                results_bytes=single_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(single_summary),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got["CrossHostManifestTimed"], "1")
            self.assertEqual(got["CrossHostManifestMedian"], "1.05")
            self.assertEqual(
                got["CrossHostManifestTiming"],
                r"For the 1 completed manifest run taking at least 1\,s on the Mac, "
                "the ratio of Linux to Mac time is 1.05.",
            )

            # 4. Multi-row timing cohort with distinct ratios (different from any
            #    published run) and the 180 s timeout excluded from count.
            multi_res = [dict(r) for r in single_res]
            multi_res[completed_indices[1]]["infer_time"] = "2.25"
            multi_res_bytes = _serialize_csv(res_header, res_cols, multi_res)
            multi_summary = copy.deepcopy(single_summary)
            multi_summary["table_sha256"]["results.csv"] = hashlib.sha256(multi_res_bytes).hexdigest()
            multi_summary["linux_over_mac"]["results"] = {
                "count": 2, "median": 1.25, "min": 0.90, "max": 1.60,
            }
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="multi-cohort",
                results_bytes=multi_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(multi_summary),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got["CrossHostManifestTimed"], "2")
            self.assertEqual(got["CrossHostManifestMedian"], "1.25")
            self.assertEqual(got["CrossHostManifestMin"], "0.90")
            self.assertEqual(got["CrossHostManifestMax"], "1.60")
            self.assertEqual(
                got["CrossHostManifestTiming"],
                r"For the 2 completed manifest runs taking at least 1\,s on the Mac, "
                "the median ratio of Linux to Mac time is 1.25 (range 0.90--1.60).",
            )

            # Counting the 180 s timeout in linux_over_mac.results.count fails closed.
            bad_timeout_count = copy.deepcopy(multi_summary)
            bad_timeout_count["linux_over_mac"]["results"]["count"] = 3
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="bad-timeout-counted",
                results_bytes=multi_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(bad_timeout_count),
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("linux_over_mac.results.count is 3 (expected 2", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            # 5. Killed ablation default with a retained 'all' row: Q5's active
            #    cell count excludes it, while the cross-host breakdown includes it
            #    so the breakdown still sums to CrossHostPairedRows.
            killed_prog = next(
                r["program"] for r in ab_rows
                if r["strategy"] == "all" and r["baseline"] == "accepts"
            )
            killed_ab = []
            for r in ab_rows:
                if r["program"] == killed_prog:
                    if r["strategy"] == "none":
                        row = dict(r, outcome="killed", baseline="killed", detail="reached: unknown")
                        killed_ab.append(row)
                    elif r["strategy"] == "all":
                        row = dict(r, baseline="killed", outcome="same", first_outcome="")
                        killed_ab.append(row)
                else:
                    killed_ab.append(dict(r))
            killed_ab_bytes = _serialize_csv(ab_header, ab_cols, killed_ab)
            killed_summary = copy.deepcopy(summary)
            killed_summary["table_sha256"]["ablation.csv"] = hashlib.sha256(killed_ab_bytes).hexdigest()
            killed_summary["paired_by_table"]["ablation"] = len(killed_ab)
            killed_summary["paired_rows"] = sum(killed_summary["paired_by_table"].values())
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="killed-default-retained-all",
                ablation_bytes=killed_ab_bytes,
                cross_host_bytes=encode_summary(killed_summary),
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            excluded_progs = {
                r["program"] for r in killed_ab
                if r["strategy"] == "none" and r["outcome"] in ("timeout", "killed")
            }
            expected_recorded = sum(r["strategy"] != "none" for r in killed_ab)
            expected_active = sum(
                r["strategy"] != "none" and r["program"] not in excluded_progs
                for r in killed_ab
            )
            self.assertGreater(expected_recorded, expected_active)
            self.assertEqual(int(got["AblationRecordedNondefaultCells"]), expected_recorded)
            self.assertEqual(int(got["AblationNondefaultCells"]), expected_active)
            self.assertEqual(
                int(got["AllPrograms"])
                + int(got["FloorRuns"])
                + int(got["EntryAnyAllProblems"])
                + int(got["AblationAllPrograms"])
                + int(got["AblationRecordedNondefaultCells"]),
                int(got["CrossHostPairedRows"]),
            )

            # 6. Stale results.csv (one extra byte) with committed summary fails closed.
            original_res = (ROOT / "bench" / "results" / "results.csv").read_bytes()
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="stale-results-byte",
                results_bytes=original_res + b"\n",
                cross_host_bytes=summary_path.read_bytes(),
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("cross_host.json: stale summary (results.csv", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            # 7. Stale digest for each of the four tables fails closed.
            for fname in ("results.csv", "entry_any.csv", "floor_division.csv", "ablation.csv"):
                with self.subTest(stale_table=fname):
                    bad = copy.deepcopy(summary)
                    bad["table_sha256"][fname] = "0" * 64
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp,
                        label="stale-" + fname.replace(".", "-"),
                        cross_host_bytes=encode_summary(bad),
                    )
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(f"stale summary ({fname}", proc.stderr)
                    self.assertEqual(list(out_dir.iterdir()), [])

            # 8. Structural and invariant negative controls (all counts mutated
            #    relative to the live summary or the self-contained multi-row fixture).
            def mutated(base_obj, fn):
                copy_obj = copy.deepcopy(base_obj)
                fn(copy_obj)
                return encode_summary(copy_obj)

            bad_res_count = summary["paired_by_table"]["results"] - 1
            bad_total = summary["paired_rows"] - 1
            bad_manifest_cohort = manifest_stats["count"] + 1
            bad_floor_cohort = summary["linux_over_mac"]["floor_division"]["count"] + 1

            bad_live_cases = [
                ("subset-true", mutated(summary, lambda s: s.__setitem__("subset", True)), "subset must be false"),
                ("subset-int", mutated(summary, lambda s: s.__setitem__("subset", 0)), "subset must be false"),
                ("bad-revision", mutated(summary, lambda s: s.__setitem__("measured_revision", "0" * 40)), "measured_revision"),
                ("missing-digest-key", mutated(summary, lambda s: s["table_sha256"].pop("ablation.csv")), "table_sha256 must map"),
                ("extra-digest-key", mutated(summary, lambda s: s["table_sha256"].__setitem__("extra.csv", "0" * 64)), "table_sha256 must map"),
                ("bad-digest-hex", mutated(summary, lambda s: s["table_sha256"].__setitem__("results.csv", "not-hex")), "invalid SHA-256"),
                ("bad-table-count", mutated(summary, lambda s: s["paired_by_table"].__setitem__("results", bad_res_count)), "paired_by_table.results"),
                ("bad-paired-total", mutated(summary, lambda s: s.__setitem__("paired_rows", bad_total)), f"paired_rows is {bad_total}"),
                ("bool-paired-total", mutated(summary, lambda s: s.__setitem__("paired_rows", True)), "paired_rows is True"),
                ("bad-manifest-cohort", mutated(summary, lambda s: s["linux_over_mac"]["results"].__setitem__("count", bad_manifest_cohort)), f"linux_over_mac.results.count is {bad_manifest_cohort}"),
                ("bad-floor-cohort", mutated(summary, lambda s: s["linux_over_mac"]["floor_division"].__setitem__("count", bad_floor_cohort)), f"linux_over_mac.floor_division.count is {bad_floor_cohort}"),
                ("dup-json-key", b'{"subset": false, "subset": false}', "duplicate JSON key"),
                ("nan-json", b'{"subset": false, "x": NaN}', "invalid JSON constant"),
                ("non-object-json", b"[]", "expected a JSON object"),
                ("malformed-json", b"{", "invalid JSON"),
            ]
            for label, payload, expected_err in bad_live_cases:
                with self.subTest(cross_host_bad=label):
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp, label="bad-ch-" + label, cross_host_bytes=payload
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertNotIn("Traceback", proc.stderr, label)
                    self.assertEqual(list(out_dir.iterdir()), [], label)

            bad_ratio_cases = [
                ("null-median-nonempty", mutated(multi_summary, lambda s: s["linux_over_mac"]["results"].__setitem__("median", None)), "invalid linux_over_mac.results.median"),
                ("negative-min", mutated(multi_summary, lambda s: s["linux_over_mac"]["results"].__setitem__("min", -0.1)), "invalid linux_over_mac.results.min"),
                ("bool-median", mutated(multi_summary, lambda s: s["linux_over_mac"]["results"].__setitem__("median", True)), "invalid linux_over_mac.results.median"),
                ("unordered-ratios", mutated(multi_summary, lambda s: s["linux_over_mac"]["results"].update(min=1.30, median=1.25, max=1.60)), "statistics out of order"),
            ]
            for label, payload, expected_err in bad_ratio_cases:
                with self.subTest(cross_host_bad=label):
                    proc, out_dir = _run_gen_numbers_on_results(
                        tmp,
                        label="bad-ch-" + label,
                        results_bytes=multi_res_bytes,
                        floor_bytes=fast_fl_bytes,
                        cross_host_bytes=payload,
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertNotIn("Traceback", proc.stderr, label)
                    self.assertEqual(list(out_dir.iterdir()), [], label)

            # Empty cohort with non-null statistics must fail closed.
            bad_empty = copy.deepcopy(empty_summary)
            bad_empty["linux_over_mac"]["results"]["median"] = 1.0
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="bad-empty-nonnull",
                results_bytes=fast_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(bad_empty),
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("count 0 with non-null statistics", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            # Singleton cohort with unequal min/max must fail closed.
            bad_single = copy.deepcopy(single_summary)
            bad_single["linux_over_mac"]["results"].update(min=1.0, median=1.05, max=1.1)
            proc, out_dir = _run_gen_numbers_on_results(
                tmp,
                label="bad-single-unequal",
                results_bytes=single_res_bytes,
                floor_bytes=fast_fl_bytes,
                cross_host_bytes=encode_summary(bad_single),
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("singleton statistics must be equal", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            # Dangling symlink at cross_host.json must fail closed, not fall back to \tbd{}.
            link_results = Path(tmp) / "dangling-results"
            link_results.mkdir()
            for name in ("results.csv", "entry_any.csv", "ablation.csv",
                         "floor_division.csv", "toolchain.txt"):
                shutil.copy(ROOT / "bench" / "results" / name, link_results / name)
            (link_results / "cross_host.json").symlink_to(Path(tmp) / "missing.json")
            link_out = Path(tmp) / "dangling-out"
            link_out.mkdir()
            proc = _run_gen_numbers(
                ["--root", str(ROOT), "--results-dir", str(link_results), "--out", str(link_out)]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertEqual(list(link_out.iterdir()), [])

    def test_sec_eval_entry_any_and_ablation_sections_not_pending(self):
        sec_eval = (DOC_DIR / "sec-eval.tex").read_text(encoding="utf-8")
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        start = sec_eval.index(r"\paragraph{Without the root preconditions}")
        end = sec_eval.index(r"\subsection{Threats to validity}")
        span = sec_eval[start:end]
        self.assertNotIn(r"\pending", span)
        used = sorted(set(re.findall(r"\\N([A-Z][A-Za-z]*)", span)))
        self.assertTrue(any(m.startswith("EntryAny") for m in used), used)
        self.assertTrue(any(m.startswith("Ablation") for m in used), used)
        missing = [m for m in used if m not in macros]
        self.assertEqual(missing, [], f"Undefined macros in sec-eval.tex: {missing}")


def _parse_paper_inputs(text):
    """The project-relative paths and globs that paper-inputs.sexp lists."""
    text = re.sub(r";[^\n]*", "", text).strip()
    if not (text.startswith("(") and text.endswith(")")):
        raise ValueError("paper-inputs.sexp: expected one list")
    inputs = []
    item = re.compile(r"\(glob_files\s+([^\s()]+)\s*\)|([^\s()]+)")
    rest = text[1:-1].strip()
    while rest:
        m = item.match(rest)
        if not m:
            raise ValueError(f"paper-inputs.sexp: unexpected form at {rest[:40]!r}")
        path = m.group(1) or m.group(2)
        root = "%{project_root}/"
        path = path[len(root):] if path.startswith(root) else f"doc/icfp27/{path}"
        if not re.fullmatch(r"[A-Za-z0-9_.*/-]+", path) or ".." in path:
            raise ValueError(f"paper-inputs.sexp: unexpected path {path!r}")
        inputs.append(path)
        rest = rest[m.end():].lstrip()
    if not inputs:
        raise ValueError("paper-inputs.sexp: no inputs")
    return inputs


def _parse_workflow_paths(text):
    """The patterns of the workflow's one `paths:` list."""
    lines = _split_physical_lines(text)
    starts = [i for i, line in enumerate(lines) if re.match(r" *paths(-ignore)?:", line)]
    if len(starts) != 1 or not re.fullmatch(r" *paths:", lines[starts[0]]):
        raise ValueError("paper.yml: expected one `paths:` list")
    indent = lines[starts[0]].index("p")
    patterns = []
    for line in lines[starts[0] + 1:]:
        if line.strip() and len(line) - len(line.lstrip(" ")) <= indent:
            break
        m = re.fullmatch(r" +- '([^']+)'", line)
        if not m:
            raise ValueError(f"paper.yml: unexpected line in `paths:`: {line!r}")
        patterns.append(m.group(1))
    if not patterns:
        raise ValueError("paper.yml: no paths")
    return patterns


def _path_pattern(pattern):
    if not re.fullmatch(r"[A-Za-z0-9_.*/-]+", pattern):
        raise ValueError(f"paper.yml: unexpected pattern {pattern!r}")
    return re.compile("".join({"**": ".*", "*": "[^/]*"}.get(part, re.escape(part))
                              for part in re.split(r"(\*\*|\*)", pattern)))


def _uncovered(inputs, patterns):
    """The inputs that no pattern covers. Only a wildcard matches a `*` of an
    input, so a pattern that matches the glob also matches every file of it."""
    compiled = [_path_pattern(p) for p in patterns]
    return [path for path in inputs if not any(p.fullmatch(path) for p in compiled)]


class PaperPathFilterTest(unittest.TestCase):
    def test_a_change_to_any_input_runs_the_paper_check(self):
        inputs = _parse_paper_inputs(_read_raw_utf8(DOC_DIR / "paper-inputs.sexp"))
        patterns = _parse_workflow_paths(
            _read_raw_utf8(ROOT / ".github" / "workflows" / "paper.yml"))
        self.assertIn("doc/icfp27/paper.tex", inputs)
        self.assertEqual(_uncovered(inputs, patterns), [])

    def test_an_uncovered_input_is_named(self):
        inputs = _parse_paper_inputs(
            "; the inputs\n(paper.tex %{project_root}/src/Smt.ml\n"
            " (glob_files %{project_root}/bench/a/*.csv)\n (glob_files sec-*.tex))\n")
        self.assertEqual(inputs, ["doc/icfp27/paper.tex", "src/Smt.ml", "bench/a/*.csv",
                                  "doc/icfp27/sec-*.tex"])
        for patterns, missed in (
                (["doc/**", "src/Smt.ml", "bench/**"], []),
                (["doc/**", "src/*.ml", "bench/*/*.csv"], []),
                (["doc/*", "src/Smt.ml", "bench/a/*"],
                 ["doc/icfp27/paper.tex", "doc/icfp27/sec-*.tex"]),
                (["doc/**", "src/Smt_ml", "bench/a/x*.csv"], ["src/Smt.ml", "bench/a/*.csv"]),
        ):
            with self.subTest(patterns=patterns):
                self.assertEqual(_uncovered(inputs, patterns), missed)

    def test_unknown_forms_are_refused(self):
        for text in ("", "()", "paper.tex", "(paper.tex", "((source_tree doc))", "(a (b))",
                     "((glob_files_rec *.tex))", "(%{dep:paper.tex})", "(../dune)", "(a?.tex)",
                     '("paper.tex")', "(a) (b)"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                _parse_paper_inputs(text)
        for text in ("", "    paths:\n", "    paths: ['a']\n", "    paths:\n      - a\n",
                     "    paths:\n      - 'a'\n    paths:\n      - 'b'\n",
                     "    paths-ignore:\n      - 'a'\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                _parse_workflow_paths(text)
        for pattern in ("!doc/**", "doc/?", "doc/[a-z]", "doc/a+"):
            with self.subTest(pattern=pattern), self.assertRaises(ValueError):
                _path_pattern(pattern)


class TexPackageListSyncTest(unittest.TestCase):
    def test_readme_and_paper_workflow_ubuntu_tex_packages_match(self):
        readme_text = _read_raw_utf8(ROOT / "README.md")
        workflow_text = _read_raw_utf8(ROOT / ".github" / "workflows" / "paper.yml")
        readme_pkgs = _parse_readme_apt_tex_packages(readme_text)
        workflow_pkgs = _parse_workflow_apt_tex_packages(workflow_text)
        self.assertEqual(readme_pkgs, workflow_pkgs)

        # Negative controls: self-contained fixtures detect package drift
        # without pinning the live files to a specific package name or count.
        sample_readme = (
            "```\n"
            "sudo apt-get install latexmk texlive-latex-base \\\n"
            "  texlive-publishers\n"
            "```\n"
        )
        sample_workflow = (
            "      - name: Install TeX packages from README.md\n"
            "        run: |\n"
            "          .github/scripts/install-paper-deps.sh \\\n"
            "            latexmk texlive-latex-base \\\n"
            "            texlive-publishers\n"
        )
        self.assertEqual(
            _parse_readme_apt_tex_packages(sample_readme),
            _parse_workflow_apt_tex_packages(sample_workflow),
        )
        # File-backed newline controls through the same raw UTF-8 reader:
        # CRLF is accepted and bare CR fails closed.
        with tempfile.TemporaryDirectory(
            prefix="invargent-tex-pkg-newlines-", dir=_temp_parent()
        ) as tmp:
            readme_crlf = Path(tmp) / "README.crlf.md"
            readme_crlf.write_bytes(sample_readme.replace("\n", "\r\n").encode("utf-8"))
            self.assertEqual(
                _parse_readme_apt_tex_packages(_read_raw_utf8(readme_crlf)),
                ["latexmk", "texlive-latex-base", "texlive-publishers"],
            )
            readme_cr = Path(tmp) / "README.cr.md"
            readme_cr.write_bytes(sample_readme.replace("\n", "\r").encode("utf-8"))
            with self.assertRaises(ValueError):
                _parse_readme_apt_tex_packages(_read_raw_utf8(readme_cr))

            workflow_crlf = Path(tmp) / "paper.crlf.yml"
            workflow_crlf.write_bytes(sample_workflow.replace("\n", "\r\n").encode("utf-8"))
            self.assertEqual(
                _parse_workflow_apt_tex_packages(_read_raw_utf8(workflow_crlf)),
                ["latexmk", "texlive-latex-base", "texlive-publishers"],
            )
            workflow_cr = Path(tmp) / "paper.cr.yml"
            workflow_cr.write_bytes(sample_workflow.replace("\n", "\r").encode("utf-8"))
            with self.assertRaises(ValueError):
                _parse_workflow_apt_tex_packages(_read_raw_utf8(workflow_cr))
        # Positive control: ordinary indented continuation where indentation
        # (without trailing space before `\`) still separates the arguments.
        indented_readme = (
            "```\n"
            "sudo apt-get install latexmk\\\n"
            "  texlive-latex-base texlive-publishers\n"
            "```\n"
        )
        self.assertEqual(
            _parse_readme_apt_tex_packages(indented_readme),
            ["latexmk", "texlive-latex-base", "texlive-publishers"],
        )
        # Positive control: YAML literal content may contain a tab after the
        # first content line's space indentation, and the shell splits on it.
        tab_after_yaml_indent = (
            "      - name: Install TeX packages from README.md\n"
            "        run: |\n"
            "          .github/scripts/install-paper-deps.sh \\\n"
            "          \tlatexmk texlive-latex-base \\\n"
            "            texlive-publishers\n"
        )
        self.assertEqual(
            _parse_workflow_apt_tex_packages(tab_after_yaml_indent),
            ["latexmk", "texlive-latex-base", "texlive-publishers"],
        )
        # Negative control: `latexmk\` followed by column-1 `texlive-latex-base`
        # concatenates into one shell argument and fails comparison with workflow.
        joined_token_readme = (
            "```\n"
            "sudo apt-get install latexmk\\\n"
            "texlive-latex-base texlive-publishers\n"
            "```\n"
        )
        self.assertEqual(
            _parse_readme_apt_tex_packages(joined_token_readme),
            ["latexmktexlive-latex-base", "texlive-publishers"],
        )
        self.assertNotEqual(
            _parse_readme_apt_tex_packages(joined_token_readme),
            _parse_workflow_apt_tex_packages(sample_workflow),
        )
        # Negative control: same concatenation at the YAML literal block's own
        # left margin (first-line scalar indentation stripped before deleting `\<newline>`).
        joined_token_workflow = (
            "      - name: Install TeX packages from README.md\n"
            "        run: |\n"
            "          .github/scripts/install-paper-deps.sh latexmk\\\n"
            "          texlive-latex-base texlive-publishers\n"
        )
        self.assertEqual(
            _parse_workflow_apt_tex_packages(joined_token_workflow),
            ["latexmktexlive-latex-base", "texlive-publishers"],
        )
        self.assertNotEqual(
            _parse_readme_apt_tex_packages(sample_readme),
            _parse_workflow_apt_tex_packages(joined_token_workflow),
        )
        self.assertNotEqual(
            _parse_readme_apt_tex_packages(
                sample_readme.replace("  texlive-publishers\n", "  texlive-science\n")
            ),
            _parse_workflow_apt_tex_packages(sample_workflow),
        )
        self.assertNotEqual(
            _parse_readme_apt_tex_packages(sample_readme),
            _parse_workflow_apt_tex_packages(
                sample_workflow.replace(
                    "texlive-publishers", "texlive-publishers texlive-extra-utils"
                )
            ),
        )

        # Negative controls: malformed, missing, indented-fence, Unicode-separator,
        # nonbreaking-space, or whitespace-after-backslash continuations fail closed.
        for label, bad_readme in (
            ("missing_block", "no apt command here\n"),
            ("unclosed_fence", "```\nsudo apt-get install latexmk\n"),
            (
                "indented_fence",
                "  ```\n  sudo apt-get install latexmk\\\n  texlive-latex-base\n  ```\n",
            ),
            ("duplicate_pkg", "```\nsudo apt-get install latexmk latexmk\n```\n"),
            ("shell_meta", "```\nsudo apt-get install latexmk; true\n```\n"),
            ("extra_line", "```\nsudo apt-get install latexmk\necho ok\n```\n"),
            ("nbsp_separator", "```\nsudo apt-get install latexmk\u00a0texlive-latex-base\n```\n"),
            (
                "unicode_line_sep_after_backslash",
                "```\nsudo apt-get install latexmk\\\u2028texlive-latex-base\n```\n",
            ),
            (
                "space_after_backslash",
                "```\nsudo apt-get install latexmk \\ \n  texlive-latex-base\n```\n",
            ),
            (
                "tab_after_backslash",
                "```\nsudo apt-get install latexmk \\\t\n  texlive-latex-base\n```\n",
            ),
        ):
            with self.subTest(bad_readme=label):
                with self.assertRaises(ValueError):
                    _parse_readme_apt_tex_packages(bad_readme)

        for label, bad_workflow in (
            ("missing_step", "jobs:\n  paper-check:\n    steps: []\n"),
            (
                "missing_run_block",
                "      - name: Install TeX packages from README.md\n"
                "        run: sudo apt-get install -y latexmk\n",
            ),
            (
                "wrong_prefix",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          sudo apt-get install -y latexmk\n",
            ),
            (
                "under_indented_content_line",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          .github/scripts/install-paper-deps.sh \\\n"
                "         latexmk texlive-latex-base\n",
            ),
            (
                "duplicate_pkg",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          .github/scripts/install-paper-deps.sh latexmk latexmk\n",
            ),
            (
                "nbsp_separator",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          .github/scripts/install-paper-deps.sh latexmk\u00a0texlive-latex-base\n",
            ),
            (
                "unicode_line_sep_after_backslash",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          .github/scripts/install-paper-deps.sh latexmk\\\u2028texlive-latex-base\n",
            ),
            (
                "space_after_backslash",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          .github/scripts/install-paper-deps.sh \\ \n"
                "            latexmk\n",
            ),
        ):
            with self.subTest(bad_workflow=label):
                with self.assertRaises(ValueError):
                    _parse_workflow_apt_tex_packages(bad_workflow)


if __name__ == "__main__":
    unittest.main()
