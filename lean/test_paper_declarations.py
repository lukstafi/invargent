"""Negative controls for check_paper_declarations.py after lake build."""

import unittest

from check_paper_declarations import (
    APPENDIX, DESIGNATED, ICFP, LEAN, TILING_MAP, check_declarations, check_paths,
)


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
\newcommand{\leandecl}[2]{\texttt{#2}}
\paragraph{Machine-checked steps}
\leandecl{InvarGenT.Obligation}{Formula.missing\_step}
"""
        with self.assertRaisesRegex(ValueError, r"unknown declaration InvarGenT\.Formula\.missing_step"):
            check_declarations({ICFP: appendix})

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
            check_paths(workflow, [DESIGNATED, ICFP], [note])
        for path in [DESIGNATED, ICFP, note]:
            self.assertIn(path.relative_to(LEAN.parent).as_posix(), str(error.exception))


if __name__ == "__main__":
    unittest.main()
