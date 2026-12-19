"""Negative controls for check_paper_declarations.py after lake build."""

import unittest

from check_paper_declarations import DESIGNATED, ICFP, LEAN, check_declarations, check_paths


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
