"""Unit tests for src/check_parser_conflicts.py diagnostic parsing and limits."""

import contextlib
import io
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_parser_conflicts as cpc


class CheckParserConflictsTest(unittest.TestCase):
    def _run_with_stderr(self, stderr_text):
        with tempfile.TemporaryDirectory(prefix="invargent-parser-conflicts-") as tmp:
            tmp_dir = Path(tmp)
            fake_yacc = tmp_dir / "fake_ocamlyacc"
            fake_yacc.write_text(
                f"#!{sys.executable}\n"
                "import os, sys\n"
                "assert os.environ.get('LC_ALL') == 'C', os.environ.get('LC_ALL')\n"
                f"sys.stderr.write({stderr_text!r})\n",
                encoding="utf-8",
            )
            fake_yacc.chmod(fake_yacc.stat().st_mode | stat.S_IXUSR)
            grammar = tmp_dir / "Parser.mly"
            grammar.write_text("", encoding="utf-8")
            stdout = io.StringIO()
            with contextlib.redirect_stdout(stdout):
                cpc.main(str(fake_yacc), str(grammar))
            return stdout.getvalue().strip()

    def test_accepts_zero_single_kind_and_combined_diagnostics(self):
        cases = [
            ("", "Parser.mly: 0 shift/reduce conflicts, 0 reduce/reduce conflicts"),
            ("1 shift/reduce conflict.\n",
             "Parser.mly: 1 shift/reduce conflicts, 0 reduce/reduce conflicts"),
            ("44 shift/reduce conflicts.\n",
             "Parser.mly: 44 shift/reduce conflicts, 0 reduce/reduce conflicts"),
            ("1 reduce/reduce conflict.\n",
             "Parser.mly: 0 shift/reduce conflicts, 1 reduce/reduce conflicts"),
            ("37 reduce/reduce conflicts.\n",
             "Parser.mly: 0 shift/reduce conflicts, 37 reduce/reduce conflicts"),
            ("1 shift/reduce conflict, 1 reduce/reduce conflict.\n",
             "Parser.mly: 1 shift/reduce conflicts, 1 reduce/reduce conflicts"),
            ("44 shift/reduce conflicts, 37 reduce/reduce conflicts.\n",
             "Parser.mly: 44 shift/reduce conflicts, 37 reduce/reduce conflicts"),
        ]
        for stderr_text, expected in cases:
            with self.subTest(stderr=stderr_text):
                self.assertEqual(self._run_with_stderr(stderr_text), expected)

    def test_rejects_over_baseline_and_unrecognized_diagnostics(self):
        cases = [
            ("45 shift/reduce conflicts.\n", "exceeds the baseline"),
            ("38 reduce/reduce conflicts.\n", "exceeds the baseline"),
            ("44 shift/reduce conflicts, 38 reduce/reduce conflicts.\n", "exceeds the baseline"),
            ("3 reduce/reduce conflicts, 4 shift/reduce conflicts.\n",
             "Unrecognized ocamlyacc diagnostic"),
            ("warning: unused nonterminal foo.\n", "Unrecognized ocamlyacc diagnostic"),
        ]
        for stderr_text, expected_error in cases:
            with self.subTest(stderr=stderr_text):
                with self.assertRaises(SystemExit) as ctx:
                    self._run_with_stderr(stderr_text)
                self.assertIn(expected_error, str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
