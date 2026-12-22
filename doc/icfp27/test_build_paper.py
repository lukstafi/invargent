#!/usr/bin/env python3
"""Regression tests for doc/icfp27/build-paper.sh."""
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
BUILD_PAPER_SH = DOC_DIR / "build-paper.sh"
GEN_NUMBERS_PY = DOC_DIR / "gen_numbers.py"

MINIMAL_ACMART_TEX = (
    "\\documentclass[acmsmall,screen,anonymous,review]{acmart}\n"
    "\\begin{document}\n"
    "Hello.\n"
    "\\end{document}\n"
)


def _temp_parent():
    parent = os.environ.get("RUNNER_TEMP")
    return parent if parent and os.path.isdir(parent) else None


def _base_tex_env():
    # Strip inherited TeX search-path overrides (e.g. TEXINPUTS_pdflatex) so an
    # external copy of a hidden file cannot leak past the mirrored TEXMF root.
    return {
        k: v
        for k, v in os.environ.items()
        if not re.match(r"^(TEXINPUTS|BSTINPUTS)(_|$)", k)
    }


def _kpse_var(name, env):
    return subprocess.check_output(
        ["kpsewhich", f"-var-value={name}"], env=env, text=True, timeout=30
    ).strip()


def _kpse_expand_roots(env):
    expanded = subprocess.check_output(
        ["kpsewhich", "-expand-braces=$TEXMF"], env=env, text=True, timeout=30
    ).strip()
    roots = []
    for raw in expanded.split(":"):
        cleaned = raw.lstrip("!")
        if cleaned:
            roots.append(cleaned)
    return roots


def _replace_texmf_root(expr, old_roots, new_root, strip_bang):
    # Replace only exact path tokens delimited by kpathsea separators so a root
    # that is a prefix of another (e.g. /usr/share/texmf vs .../texmf-dist) is
    # never rewritten inside the longer path.
    parts = re.split(r"([{},:])", expr)
    out = []
    for part in parts:
        if part in ("", "{", "}", ",", ":"):
            out.append(part)
            continue
        bang = "!!" if part.startswith("!!") else ""
        body = part[2:] if bang else part
        if body in old_roots:
            prefix = "" if strip_bang else bang
            out.append(prefix + new_root)
        else:
            out.append(part)
    return "".join(out)


def _filter_lsr(src_lsr, dst_lsr, hide_rels):
    hide_by_dir = {}
    for rel in hide_rels:
        key = rel.parent.as_posix().lstrip("./").rstrip("/")
        hide_by_dir.setdefault(key, set()).add(rel.name)
    cur_dir = None
    with (
        open(src_lsr, "r", encoding="utf-8", errors="surrogateescape") as fin,
        open(dst_lsr, "w", encoding="utf-8", errors="surrogateescape") as fout,
    ):
        for line in fin:
            stripped = line.rstrip("\r\n")
            if stripped.endswith(":"):
                cur_dir = stripped[:-1].strip().lstrip("./").rstrip("/")
                fout.write(line)
            elif cur_dir in hide_by_dir and stripped in hide_by_dir[cur_dir]:
                continue
            else:
                fout.write(line)


def _mirror_tree_hiding(src_root, dst_root, hide_rels):
    dst_root.mkdir(parents=True)
    expand_dirs = {Path(".")}
    for rel in hide_rels:
        for parent in rel.parents:
            expand_dirs.add(parent)
    hide_set = set(hide_rels)

    for rel_dir in sorted(expand_dirs, key=lambda p: len(p.parts)):
        src_dir = src_root / rel_dir
        dst_dir = dst_root / rel_dir
        dst_dir.mkdir(parents=True, exist_ok=True)
        for entry in src_dir.iterdir():
            rel_entry = (
                Path(entry.name) if rel_dir == Path(".") else rel_dir / entry.name
            )
            if rel_entry in hide_set or rel_entry in expand_dirs or rel_entry == Path("ls-R"):
                continue
            os.symlink(entry, dst_dir / entry.name)

    src_lsr = src_root / "ls-R"
    if src_lsr.is_file():
        _filter_lsr(src_lsr, dst_root / "ls-R", hide_rels)
        return True
    return False


def _make_env_hiding(tmp, filenames, home_dir):
    env = _base_tex_env()
    roots = _kpse_expand_roots(env)
    texmf = _kpse_var("TEXMF", env)
    texmfdbs = _kpse_var("TEXMFDBS", env)
    texmfdist = _kpse_var("TEXMFDIST", env)

    # Group hidden files by the most specific TEXMF root containing each file.
    by_root = {}
    for fn in filenames:
        located = subprocess.check_output(
            ["kpsewhich", "--progname=pdflatex", fn], env=env, text=True, timeout=30
        ).strip()
        if not located:
            raise AssertionError(f"Host TeX installation is missing {fn}")
        loc_path = Path(located)
        loc_resolved = loc_path.resolve()
        matched = None
        for root_str in sorted(roots, key=len, reverse=True):
            root_path = Path(root_str)
            try:
                rel = loc_path.relative_to(root_path)
                matched = (root_str, root_path, rel)
                break
            except ValueError:
                pass
            try:
                rel = loc_resolved.relative_to(root_path.resolve())
                matched = (root_str, root_path.resolve(), rel)
                break
            except ValueError:
                pass
        if matched is None:
            raise AssertionError(f"{located} is outside TEXMF roots {roots}")
        root_str, root_path, rel = matched
        by_root.setdefault((root_str, root_path), []).append(rel)

    for idx, ((root_str, root_path), rels) in enumerate(by_root.items()):
        mirror = tmp / f"texmf-{idx}"
        has_lsr = _mirror_tree_hiding(root_path, mirror, rels)
        old_roots = {root_str, str(root_path), str(root_path.resolve())}
        strip_bang = not has_lsr
        texmf = _replace_texmf_root(texmf, old_roots, str(mirror), strip_bang)
        texmfdbs = _replace_texmf_root(texmfdbs, old_roots, str(mirror), strip_bang)
        if texmfdist in old_roots:
            texmfdist = str(mirror)

    env["TEXMF"] = texmf
    env["TEXMFDBS"] = texmfdbs
    env["TEXMFDIST"] = texmfdist
    env["HOME"] = str(home_dir)

    for fn in filenames:
        probe = subprocess.run(
            ["kpsewhich", "--progname=pdflatex", fn],
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
        )
        if probe.returncode == 0:
            raise AssertionError(
                f"Failed to hide {fn}; kpsewhich still found {probe.stdout.strip()}"
            )
    return env


def _prepare_workdir(work):
    work.mkdir(parents=True)
    shutil.copy(BUILD_PAPER_SH, work / "build-paper.sh")
    shutil.copy(GEN_NUMBERS_PY, work / "gen_numbers.py")
    shutil.copy(DOC_DIR / "count_checker.ml", work / "count_checker.ml")
    (work / "paper.tex").write_text(MINIMAL_ACMART_TEX, encoding="utf-8")


class BuildPaperTest(unittest.TestCase):
    def test_failed_count_preserves_checker_macro(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as td:
            work = Path(td) / "work"
            _prepare_workdir(work)
            macro = work / "checker-lines.tex"
            previous = b"\\newcommand{\\NCheckerLines}{42}\n"
            macro.write_bytes(previous)
            (work / "count_checker.ml").write_text(
                'print_endline "partial output"; exit 23\n', encoding="utf-8")
            proc = subprocess.run(
                ["sh", "build-paper.sh", str(ROOT)], cwd=work,
                capture_output=True, text=True, timeout=30)
            self.assertEqual(proc.returncode, 23, proc.stderr)
            self.assertEqual(macro.read_bytes(), previous)

    def test_invargent_ocaml_names_the_toplevel(self):
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as td:
            work = Path(td) / "work"
            _prepare_workdir(work)
            toplevel = Path(td) / "toplevel"
            toplevel.write_text("#!/bin/sh\nexit 23\n", encoding="utf-8")
            toplevel.chmod(0o755)
            env = dict(os.environ, INVARGENT_OCAML=str(toplevel))
            proc = subprocess.run(
                ["sh", "build-paper.sh", str(ROOT)], cwd=work, env=env,
                capture_output=True, text=True, timeout=30)
            self.assertEqual(proc.returncode, 23, proc.stdout + proc.stderr)

    def test_pdf_bytes_ignore_directory_and_inherited_date(self):
        # paper.pdf is committed, so an unchanged paper must rebuild to the
        # same bytes. The inherited dates stand in for two build times.
        # TeX's own date is checked apart from the bytes: without
        # FORCE_SOURCE_DATE it is today's in both builds, and acmart prints
        # its month.
        pdfs = []
        with tempfile.TemporaryDirectory(dir=_temp_parent()) as td:
            for name, epoch in (("a", "1700000000"), ("nested/b", "1800000000")):
                work = Path(td) / name
                _prepare_workdir(work)
                (work / "paper.tex").write_text(
                    MINIMAL_ACMART_TEX.replace(
                        "Hello.", "Hello.\\typeout{TeX date \\the\\year-\\the\\month-\\the\\day.}"),
                    encoding="utf-8")
                env = dict(os.environ, SOURCE_DATE_EPOCH=epoch)
                env.pop("FORCE_SOURCE_DATE", None)
                proc = subprocess.run(
                    ["sh", "build-paper.sh", str(ROOT)], cwd=work, env=env,
                    capture_output=True, text=True, timeout=120)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn(
                    "TeX date 2026-12-1.",
                    (work / "paper.log").read_text(encoding="utf-8", errors="replace"))
                pdfs.append((work / "paper.pdf").read_bytes())
        self.assertTrue(pdfs[0] == pdfs[1], "two builds of one paper differ")

    def test_acmart_font_fallback_rejected_despite_latexmkrc_outdir(self):
        # Without libertine, acmart falls back to Computer Modern and exits 0.
        # build-paper.sh must still read paper.log in '.' (overriding any
        # .latexmkrc $out_dir/$aux_dir) and fail on acmart's font warning.
        with tempfile.TemporaryDirectory(
            prefix="invargent-build-paper-fallback-", dir=_temp_parent()
        ) as td:
            td_path = Path(td)
            work = td_path / "work"
            home = td_path / "home"
            home.mkdir()
            _prepare_workdir(work)
            (work / ".latexmkrc").write_text(
                "$out_dir = 'out';\n$aux_dir = 'aux';\n", encoding="utf-8"
            )
            env = _make_env_hiding(td_path / "env", ["libertine.sty"], home)
            proc = subprocess.run(
                ["sh", "build-paper.sh", str(ROOT)],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertTrue(
                (work / "paper.pdf").is_file(),
                "Expected latexmk to finish building paper.pdf in '.' before the font check rejected it",
            )
            self.assertIn("Class acmart Warning: You do not have", proc.stderr)
            self.assertIn("libertine", proc.stderr)
            self.assertIn(
                "build-paper.sh: acmart fell back to Computer Modern fonts.",
                proc.stderr,
            )

    def test_missing_packages_diagnostic_lists_all_hidden(self):
        # pdflatex stops at the first missing file (acmart.cls); build-paper.sh
        # must still probe and report every missing package from its list.
        with tempfile.TemporaryDirectory(
            prefix="invargent-build-paper-missing-", dir=_temp_parent()
        ) as td:
            td_path = Path(td)
            work = td_path / "work"
            home = td_path / "home"
            home.mkdir()
            _prepare_workdir(work)
            env = _make_env_hiding(
                td_path / "env", ["acmart.cls", "libertine.sty"], home
            )
            proc = subprocess.run(
                ["sh", "build-paper.sh", str(ROOT)],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            prefix = "build-paper.sh: kpsewhich cannot find these TeX packages:"
            diag_lines = [
                line for line in proc.stderr.splitlines() if prefix in line
            ]
            self.assertEqual(len(diag_lines), 1, proc.stderr)
            reported = diag_lines[0].split(prefix, 1)[1].split()
            self.assertEqual(sorted(reported), ["acmart", "libertine"], proc.stderr)
            self.assertIn("Install them with: tlmgr install", proc.stderr)

    def test_missing_latexmk_fails_fast(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-build-paper-nolatexmk-", dir=_temp_parent()
        ) as td:
            td_path = Path(td)
            work = td_path / "work"
            empty_bin = td_path / "bin"
            empty_bin.mkdir()
            _prepare_workdir(work)
            env = os.environ.copy()
            env["PATH"] = str(empty_bin)
            proc = subprocess.run(
                ["/bin/sh", "build-paper.sh", str(ROOT)],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("build-paper.sh: latexmk is missing.", proc.stderr)


if __name__ == "__main__":
    unittest.main()
