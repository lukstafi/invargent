#!/usr/bin/env python3
r"""Regression tests for doc/icfp27/gen_numbers.py and Ubuntu TeX package list sync.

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
    `sudo DEBIAN_FRONTEND=noninteractive apt-get install -y <pkg>...`.
  - Lines are split on physical newlines (`\n` / `\r\n`) only, POSIX `\<newline>`
    pairs are deleted verbatim, and package tokens are split only on ASCII spaces
    and tabs and must match `^[a-z0-9][a-z0-9+.-]*$` with no duplicates.
- Deliberately not read: prose outside fenced blocks, `tlmgr install` blocks,
  other workflow steps, YAML anchors/folded blocks, or arbitrary shell syntax.
  Missing, duplicated, unclosed, or malformed blocks fail closed with ValueError.
"""
import csv
import io
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

if __package__:
    from .gen_numbers_test_support import run_gen_numbers, run_gen_numbers_on_raw
else:
    from gen_numbers_test_support import run_gen_numbers, run_gen_numbers_on_raw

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
    entry_any_bytes=None,
    ablation_bytes=None,
    drop_files=(),
):
    case_dir = Path(tmp) / label
    root = case_dir / "root"
    results_dir = root / "bench" / "results"
    results_dir.mkdir(parents=True)
    for name in ("dsolve.tsv", "liquidhaskell.tsv"):
        shutil.copy(ROOT / "bench" / name, root / "bench" / name)
    defaults = {
        "results.csv": results_bytes,
        "entry_any.csv": entry_any_bytes,
        "ablation.csv": ablation_bytes,
        "toolchain.txt": None,
    }
    for name, raw in defaults.items():
        if name in drop_files:
            continue
        dst = results_dir / name
        if raw is None:
            shutil.copy(ROOT / "bench" / "results" / name, dst)
        else:
            dst.write_bytes(raw)
    out_dir = case_dir / "out"
    out_dir.mkdir()
    proc = _run_gen_numbers(["--root", str(root), "--out", str(out_dir)])
    return proc, out_dir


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
                    f"paper.yml: expected 1 apt-get command in step, got {len(cmds)}"
                )
            cmd = cmds[0].lstrip(" \t")
            prefix = "sudo DEBIAN_FRONTEND=noninteractive apt-get install -y "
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
                    self.assertIn("has no column for %s:" % solver, proc.stderr)
                    self.assertIn("rerun bench/evaluate.py", proc.stderr)
                    self.assertNotIn("Traceback", proc.stderr)
            with self.subTest(solver="empty"):
                proc, _ = _run_gen_numbers_on_raw(tmp, b"", out_name="out-empty")
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("has no column for spacer, spacer_int, eldarica:", proc.stderr)
                self.assertIn("rerun bench/evaluate.py", proc.stderr)
                self.assertNotIn("Traceback", proc.stderr)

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
            results_dir.mkdir()
            for name in ("dsolve.tsv", "liquidhaskell.tsv"):
                shutil.copy(ROOT / "bench" / name, root / "bench" / name)
            for name in ("results.csv", "entry_any.csv", "ablation.csv", "toolchain.txt"):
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
                    fn,
                )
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
                b"# invargent: facc6d2649e24112ffb258ae5707e7241e9bf6c5\n"
                b"# z3: Z3 version 5.4.1 - 64 bit\n"
                b"# box: test-box\n"
                + (ROOT / "bench" / "results" / "results.csv").read_bytes()
            )
            proc, out_dir = _run_gen_numbers_on_raw(tmp, raw_csv)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fn in ("numbers.tex", "tables.tex"):
                self.assertEqual(
                    (out_dir / fn).read_bytes(),
                    (DOC_DIR / fn).read_bytes(),
                    fn,
                )

    def test_accepts_archived_schema_without_golem(self):
        header, columns, rows = _read_csv_with_header(
            ROOT / "bench" / "results" / "results.csv"
        )
        self.assertIn("golem", columns)
        # Keep the current programs and outcomes while replaying the archived
        # solver schema. The provenance test above compares the current TeX.
        archived_columns = [c for c in columns if c != "golem" and not c.startswith("golem_")]
        archived_header = [line for line in header if not line.startswith("golem:")]
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-no-golem-", dir=_temp_parent()
        ) as tmp:
            proc, out_dir = _run_gen_numbers_on_rows(
                tmp, archived_header, archived_columns, rows
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            tables = (out_dir / "tables.tex").read_text(encoding="utf-8")
            self.assertEqual(macros["AllGolem"], r"\tbd{}")
            self.assertNotIn("MainGolem", macros)
            self.assertIn(" & Spacer & Spacer (Int) & Eldarica & Any & None ", tables)
            self.assertNotIn(" & Golem", tables)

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

            # 2. Archived schema without golem defines EntryAnyAllGolem* as \tbd{}.
            no_golem_cols = [c for c in cols if "golem" not in c]
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="no-golem", entry_any_bytes=_serialize_csv(header, no_golem_cols, rows)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_ng = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got_ng["EntryAnySolvers"], "3")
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

            bad_cases = [
                ("dup-col", _serialize_csv(header, cols + ["entries_differ"], rows), "duplicate CSV columns"),
                ("missing-col", _serialize_csv(header, [c for c in cols if c != "entries_differ"], rows), "has no column for entries_differ"),
                ("partial-golem", _serialize_csv(header, [c for c in cols if c != "any_golem_model"], rows), "incomplete golem columns"),
                ("dup-prog", _serialize_csv(header, cols, rows + [dict(rows[0])]), "duplicate program"),
                ("bad-differ", mutate_first({"entries_differ": "not compared"}), "invalid entries_differ"),
                ("bad-export", mutate_first({"any_export": "fails"}), "unsupported any_export"),
                ("bad-verdict", mutate_first({"any_spacer": "bogus", "any_spacer_model": ""}), "invalid any_spacer"),
                ("sat-blank-model", mutate_first({"any_spacer": "sat", "any_spacer_model": ""}), "invalid any_spacer_model"),
                ("unsat-with-model", mutate_first({"any_spacer": "unsat", "any_spacer_model": "passes"}), "unexpected any_spacer_model"),
                ("truncated-row", (",".join(cols) + "\nfoo,sprint\n").encode("utf-8"), "missing 'entries_differ' cell"),
                ("extra-cell", (",".join(cols) + "\n" + ",".join(["x"] * (len(cols) + 1)) + "\n").encode("utf-8"), "extra cells"),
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
        self.assertEqual(int(macros["AblationUnstableCells"]), 0)
        self.assertEqual(int(macros["AblationKilledCells"]), 0)
        self.assertEqual(int(macros["AblationNonAbductionOutsideSprintChanged"]), 0)
        self.assertEqual(int(macros["AblationStrategiesOutsideSprint"]), 2)
        self.assertEqual(
            int(macros["AblationStrategiesOutsideSprint"])
            + int(macros["AblationSprintOnlyStrategies"]),
            int(macros["AblationStrategiesChanged"]),
        )

        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-ablation-", dir=_temp_parent()
        ) as tmp:
            # 1. Pre-recheck ablation.csv without first_outcome column succeeds
            #    and reports 0 rechecked timeouts.
            no_first_cols = [c for c in cols if c != "first_outcome"]
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="no-first-outcome", ablation_bytes=_serialize_csv(header, no_first_cols, rows)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_nf = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(got_nf["AblationTimeoutCells"], macros["AblationTimeoutCells"])
            self.assertEqual(got_nf["AblationRecheckedTimeoutCells"], "0")

            # 2. Mutation test: changing a non-abduction DSolve cell, marking a
            #    default timeout, and adding unstable/killed cells update counts.
            mutated = [dict(r) for r in rows]
            # Find a DSolve program with an unchanged affine_retry or branch_packages cell,
            # or add a branch_packages cell on liquid_dotprod (which is unchanged).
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
            # Mark a Sprint unchanged program's `all` cell as killed, and another
            # as the evaluator's compound unstable format (also in first_outcome).
            unchanged_sprint = [
                r["program"] for r in rows
                if r["tier"] == "sprint" and r["strategy"] == "all"
                and r["outcome"] == "same" and r["baseline"] == "accepts"
            ]
            killed_prog, unstable_prog = unchanged_sprint[0], unchanged_sprint[1]
            # Turn a default-rejected Sprint program into newly accepted under `all`
            # to verify it is excluded from AllOffAccepted and counted separately.
            rejected_sprint = next(
                r["program"] for r in rows
                if r["tier"] == "sprint" and r["strategy"] == "none" and r["outcome"] == "rejects"
            )
            for r in mutated:
                if r["program"] == killed_prog and r["strategy"] == "all":
                    r["outcome"] = "killed"
                elif r["program"] == unstable_prog and r["strategy"] == "all":
                    r["outcome"] = "unstable (timeout, then same)"
                    r["first_outcome"] = "unstable (timeout, then rejects)"
                elif r["program"] == rejected_sprint and r["strategy"] == "all":
                    r["outcome"] = "accepts"
            # Mark one unchanged GADT program as default timeout and a second as
            # default killed, dropping their non-none rows.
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
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="mutated", ablation_bytes=_serialize_csv(header, cols, mutated)
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros((out_dir / "numbers.tex").read_text(encoding="utf-8"))
            self.assertEqual(int(got["AblationNonAbductionOutsideSprintChanged"]), 1)
            self.assertEqual(int(got["AblationStrategiesOutsideSprint"]), 3)
            self.assertEqual(int(got["AblationDsolveChanged"]), int(macros["AblationDsolveChanged"]) + 1)
            self.assertEqual(int(got["AblationMainChanged"]), int(macros["AblationMainChanged"]) + 1)
            self.assertIn(r"\texttt{liquid\_\allowbreak dotprod}", got["AblationMainChangedList"])
            self.assertEqual(int(got["AblationGadtDefaultTimeout"]), 1)
            self.assertEqual(int(got["AblationGadtDefaultKilled"]), 1)
            self.assertEqual(int(got["AblationGadtAblated"]), int(macros["AblationGadtAblated"]) - 2)
            self.assertEqual(int(got["AblationUnstableCells"]), 1)
            self.assertEqual(int(got["AblationKilledCells"]), 1)
            # Newly accepted default-reject stays out of AllOffAccepted.
            self.assertEqual(int(got["AblationSprintAllOffNewlyAccepted"]), 1)
            self.assertEqual(int(got["AblationAllAllOffNewlyAccepted"]), 1)
            self.assertEqual(
                int(got["AblationSprintAllOffAccepted"]),
                int(macros["AblationSprintAllOffAccepted"]) - 2,
            )
            # Killed cell is neither unchanged nor changed; unstable + newly-accepted count as changed.
            self.assertEqual(int(got["AblationSprintChanged"]), int(macros["AblationSprintChanged"]) + 2)
            self.assertEqual(int(got["AblationSprintUnchanged"]), int(macros["AblationSprintUnchanged"]) - 3)

            # 3. Fail-closed negative controls: none writes numbers.tex or tables.tex.
            proc, out_dir = _run_gen_numbers_on_results(
                tmp, label="missing-file", drop_files=("ablation.csv",)
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("ablation.csv is missing", proc.stderr)
            self.assertEqual(list(out_dir.iterdir()), [])

            no_strat_header = [h for h in header if not h.startswith("strategies:")]
            no_mode_header = [h for h in header if not h.startswith("ablation_mode:")]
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
                ("missing-strategies-header", _serialize_csv(no_strat_header, cols, rows), "expected 1 '# strategies:' header"),
                ("missing-mode-header", _serialize_csv(no_mode_header, cols, rows), "expected 1 '# ablation_mode:' header"),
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

    def test_sec_eval_entry_any_and_ablation_sections_not_pending(self):
        sec_eval = (DOC_DIR / "sec-eval.tex").read_text(encoding="utf-8")
        macros = _parse_tex_macros((DOC_DIR / "numbers.tex").read_text(encoding="utf-8"))
        start = sec_eval.index(r"\paragraph{Without the root preconditions}")
        end = sec_eval.index(r"\subsection{Threats to validity}")
        span = sec_eval[start:end]
        self.assertNotIn(r"\pending", span)
        used = sorted(set(re.findall(r"\\N([A-Za-z]+)", span)))
        self.assertTrue(any(m.startswith("EntryAny") for m in used), used)
        self.assertTrue(any(m.startswith("Ablation") for m in used), used)
        missing = [m for m in used if m not in macros]
        self.assertEqual(missing, [], f"Undefined macros in sec-eval.tex: {missing}")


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
            "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y \\\n"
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
            "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y \\\n"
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
            "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y latexmk\\\n"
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
                "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y \\\n"
                "         latexmk texlive-latex-base\n",
            ),
            (
                "duplicate_pkg",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y latexmk latexmk\n",
            ),
            (
                "nbsp_separator",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y latexmk\u00a0texlive-latex-base\n",
            ),
            (
                "unicode_line_sep_after_backslash",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y latexmk\\\u2028texlive-latex-base\n",
            ),
            (
                "space_after_backslash",
                "      - name: Install TeX packages from README.md\n"
                "        run: |\n"
                "          sudo DEBIAN_FRONTEND=noninteractive apt-get install -y \\ \n"
                "            latexmk\n",
            ),
        ):
            with self.subTest(bad_workflow=label):
                with self.assertRaises(ValueError):
                    _parse_workflow_apt_tex_packages(bad_workflow)


if __name__ == "__main__":
    unittest.main()
