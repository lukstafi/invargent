"""Tests for paper_digest.py: a changed input or a mismatched PDF warns, and nothing else does."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "paper_digest.py"


class PaperDigestTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="invargent-paper-digest-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cwd = self.root / "doc"
        self.cwd.mkdir()
        (self.cwd / "paper.pdf").write_bytes(b"%PDF old\n")
        (self.cwd / "paper.tex").write_text("text\n")
        (self.root / "results.csv").write_text("38\n")
        self.inputs = ["paper.tex", "../results.csv"]
        self.assertEqual(self.run_script("record"), "")

    def run_script(self, mode, *, github=False, status=0):
        env = {**os.environ, "GITHUB_ACTIONS": "true" if github else ""}
        result = subprocess.run(
            [sys.executable, "-B", SCRIPT, mode, "..", "paper.sha256", "paper.pdf", *self.inputs],
            cwd=self.cwd, env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return result.stdout

    def assert_warns(self, *fragments):
        output = self.run_script("check")
        self.assertTrue(output.startswith("Warning: doc/paper.pdf may lag"), output)
        for fragment in fragments:
            self.assertIn(fragment, output)
        return output

    def test_unchanged_tree_does_not_warn(self):
        self.assertEqual(self.run_script("check"),
                         "doc/paper.pdf was built from the current inputs.\n")
        self.assertNotIn("::warning", self.run_script("check", github=True))

    def test_changed_input_warns_until_paper_is_rebuilt(self):
        (self.root / "results.csv").write_text("11\n")
        output = self.assert_warns("inputs changed since it was built: results.csv.")
        self.assertNotIn("paper.tex", output)
        self.run_script("record")
        self.test_unchanged_tree_does_not_warn()

    def test_github_gets_one_annotation_line(self):
        (self.root / "results.csv").write_text("11\n")
        output = self.run_script("check", github=True)
        self.assertRegex(output, r"\A::warning file=doc/paper\.pdf,title=[^:\n]+::[^\n]+\n\Z")

    def test_added_and_removed_inputs_warn(self):
        (self.cwd / "sec-new.tex").write_text("new\n")
        self.inputs = ["paper.tex", "sec-new.tex"]
        self.assert_warns("inputs added since it was built: doc/sec-new.tex",
                          "inputs removed since it was built: results.csv")

    def test_record_committed_without_its_pdf_warns(self):
        (self.root / "results.csv").write_text("11\n")
        (self.cwd / "paper.pdf").write_bytes(b"%PDF new\n")
        self.run_script("record")
        (self.cwd / "paper.pdf").write_bytes(b"%PDF old\n")
        output = self.assert_warns("the PDF is not the one its digest file describes")
        self.assertNotIn("results.csv", output)

    def test_malformed_record_is_an_error(self):
        record = self.cwd / "paper.sha256"
        for text in ("", "<<<<<<< HEAD\n", record.read_text() * 2):
            with self.subTest(text=text):
                record.write_text(text)
                self.run_script("check", status=1)


if __name__ == "__main__":
    unittest.main()
