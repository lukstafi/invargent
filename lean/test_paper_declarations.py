"""Negative controls for check_paper_declarations.py after lake build."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_paper_declarations
from check_paper_declarations import (
    APPENDIX, DESIGNATED, ICFP, ICFP_CHECKER, ICFP_PAPER, LEAN, LEAN_MACROS, PAPERS,
    TILING_MAP, check_declarations, check_paths,
)

CHECKER_MARKER = "% lean/check_paper_declarations.py checks every Lean citation.\n"


class DeclarationChecks(unittest.TestCase):
    def test_designated_missing_name(self):
        table = r"""
\begin{table}
\midrule
Rules \& games & \code{Games.lean}: \code{MissingGame}. \\
\bottomrule
\label{tab:des-mech}
\end{table}
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration JCA\.Designated\.MissingGame"):
            check_declarations({DESIGNATED: table})

    def test_icfp_missing_name(self):
        appendix = r"""
\paragraph{Machine-checked steps}
\leandecl{InvarGenT.Obligation}{Formula.missing\_step}
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration InvarGenT\.Formula\.missing_step"):
            check_declarations({ICFP: appendix})

    def test_icfp_checker_missing_name(self):
        section = CHECKER_MARKER + r"""
The \leanmod{Lattice.Capture} module proves
\leandecl[Lattice.Capture]{InvarGenT.Lattice.Capture}{rejekt}.
\subsection{Next}
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration InvarGenT\.Lattice\.Capture\.rejekt"):
            check_declarations({ICFP_CHECKER: section})

    def test_icfp_checker_missing_module(self):
        section = CHECKER_MARKER + r"""
The \leanmod{Lattice.Captur} module.
\subsection{Next}
"""
        with self.assertRaisesRegex(ValueError, r"unknown module InvarGenT\.Lattice\.Captur"):
            check_declarations({ICFP_CHECKER: section})

    def test_icfp_checker_plain_name(self):
        section = CHECKER_MARKER + r"""
The \leanmod{Lattice.Capture} module proves \texttt{reject}.
\subsection{Next}
"""
        with self.assertRaisesRegex(ValueError, r"use \\leandecl and \\leanmod"):
            check_declarations({ICFP_CHECKER: section})

    def test_icfp_preamble(self):
        preamble = "\n".join(LEAN_MACROS) + "\n" + r"\input{sec-checker}" + "\n"
        old = preamble.replace(LEAN_MACROS[0], r"\newcommand{\leandecl}[2]{\texttt{#2}}")
        with self.assertRaisesRegex(ValueError, r"expected one .*leandecl"):
            check_declarations({ICFP_PAPER: old})
        with patch.dict(PAPERS), self.assertRaisesRegex(
            ValueError, r"sec-checker\.tex cites Lean names, and the checker does not read it"
        ):
            del PAPERS[ICFP_CHECKER]
            check_declarations({ICFP_PAPER: preamble})

    def test_icfp_nested_input(self):
        preamble = "\n".join(LEAN_MACROS) + "\n" + r"\input{outer}" + "\n"
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "outer.tex").write_text(r"\input{inner}" + "\n", encoding="utf-8")
            (root / "inner.tex").write_text(r"\leanmod{Lattice.Bits}" + "\n", encoding="utf-8")
            with patch.object(check_paper_declarations, "ICFP_PAPER", root / "paper.tex"):
                with self.assertRaisesRegex(ValueError, r"inner\.tex cites Lean names"):
                    check_declarations({ICFP_PAPER: preamble})
                for other in [r"\include{outer}", r"\input outer", r"\input{../outer}",
                              r"\InputIfFileExists{outer}{}{}", r"\import{}{outer}",
                              r"\subfile{outer}", r"\@input{outer}"]:
                    with self.assertRaisesRegex(ValueError, r"include ICFP sources only by"):
                        check_declarations({ICFP_PAPER: preamble.replace(r"\input{outer}", other)})

    def test_icfp_redefined_macro(self):
        for definition in [r"\def\leanmod{Lattice.Bits}", r"\let \leanmod\relax",
                           r"\renewcommand*{\leanmod}[1]{\texttt{Bits}}",
                           "\\def" + " " * 77 + r"\leanmod{Lattice.Bits}",
                           "\\def\n" + "\n" * 100 + r"\leanmod{Lattice.Bits}"]:
            section = definition + "\n" + CHECKER_MARKER + r"""
The \leanmod{Lattice.Bits} module.
\subsection{Next}
"""
            with self.assertRaisesRegex(ValueError, r"a Lean citation must not follow a command"):
                check_declarations({ICFP_CHECKER: section})

    def test_one_missing_name(self):
        table = r"""
\begin{table}
\midrule
Signature & \code{Terms.lean}: \code{MissingAlphabet}. \\
\bottomrule
\label{tab:one-mech}
\end{table}
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration JCA\.MissingAlphabet"):
            check_declarations({APPENDIX: table})

    def test_readme_missing_name(self):
        table = """
## Declaration map
All names below are in `JCA.Tiling` unless qualified.

| Paper step | File and declarations |
| --- | --- |
| Ports | [Ports](Ports.lean) — `Net.missing` |
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration JCA\.Tiling\.Net\.missing"):
            check_declarations({TILING_MAP: table})

    def test_wrong_module(self):
        table = r"""
\begin{table}
\midrule
Signature & \code{Presentation.lean}: \code{Alphabet}. \\
\bottomrule
\label{tab:one-mech}
\end{table}
"""
        with self.assertRaisesRegex(
            ValueError, r"JCA\.Alphabet is defined in JCA\.Terms, cited in .*JCA\.Presentation"
        ):
            check_declarations({APPENDIX: table})

    def test_missing_paths(self):
        workflow = """on:
  pull_request:
    paths:
      - 'lean/**'
      - '.github/workflows/lean.yml'
  push:
"""
        note = LEAN.parent / "jca/agent-collab/local.lean"
        with self.assertRaises(ValueError) as error:
            check_paths(workflow, [DESIGNATED, ICFP, ICFP_PAPER, ICFP_CHECKER], [note])
        for path in [DESIGNATED, ICFP, ICFP_PAPER, ICFP_CHECKER, note]:
            self.assertIn(path.relative_to(LEAN.parent).as_posix(), str(error.exception))


if __name__ == "__main__":
    unittest.main()
