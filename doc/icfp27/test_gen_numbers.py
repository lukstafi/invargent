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
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

DOC_DIR = Path(__file__).absolute().parent
ROOT = DOC_DIR.parent.parent
GEN_NUMBERS_PY = DOC_DIR / "gen_numbers.py"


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


def _run_gen_numbers(args):
    env = os.environ.copy()
    env["PYTHONWARNINGS"] = "error::ResourceWarning"
    proc = subprocess.run(
        [sys.executable, "-B", str(GEN_NUMBERS_PY)] + list(args),
        capture_output=True, text=True, timeout=60, env=env,
    )
    for line in proc.stderr.splitlines():
        if line.startswith("ResourceWarning: unclosed file "):
            raise AssertionError(
                f"gen_numbers.py leaked an open file: {line}\n{proc.stderr}"
            )
    return proc


def _run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out"):
    fake_root = Path(tmp) / "root"
    results_dir = fake_root / "bench" / "results"
    if not results_dir.is_dir():
        results_dir.mkdir(parents=True)
        for rel in (
            Path("bench") / "dsolve.tsv",
            Path("bench") / "liquidhaskell.tsv",
            Path("bench") / "results" / "toolchain.txt",
        ):
            shutil.copy(ROOT / rel, fake_root / rel)
    (results_dir / "results.csv").write_bytes(raw_csv)
    out_dir = Path(tmp) / out_name
    out_dir.mkdir(exist_ok=True)
    proc = _run_gen_numbers(["--root", str(fake_root), "--out", str(out_dir)])
    return proc, out_dir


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


def _run_gen_numbers_on_rows(tmp, header, fieldnames, rows, *, out_name="out"):
    buf = io.StringIO()
    for h in header:
        buf.write("# " + h + "\n")
    writer = csv.DictWriter(buf, fieldnames=fieldnames, extrasaction="ignore")
    writer.writeheader()
    writer.writerows(rows)
    return _run_gen_numbers_on_raw(
        tmp, buf.getvalue().encode("utf-8"), out_name=out_name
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
            for name in ("results.csv", "toolchain.txt"):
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
