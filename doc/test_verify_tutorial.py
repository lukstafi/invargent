"""Unit tests for transcript source-line diagnostics in doc/verify-tutorial.py."""

import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("verify_tutorial", HERE / "verify-tutorial.py")
vt = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(vt)


SAMPLE_MANUAL = """\
Intro line 1.
\\begin{code}
$ dune build @install
$ export PATH="$PWD/_build/install/default/bin:$PATH"
\\end{code}
Some prose.
\\begin{code}
$ invargent \\
examples/binary_upper_bound.gadt
Generated file binary_upper_bound.gadti
$ invargent -inform examples/avl_tree.gadt
val insert : ok
\\end{code}
"""


class VerifyTutorialLineTest(unittest.TestCase):
    def test_decode_transcripts_tracks_exact_source_lines(self):
        blocks = vt.extract_code_blocks(SAMPLE_MANUAL)
        entries = list(vt.decode_transcripts(blocks))
        self.assertEqual(
            [(line, cmd) for line, cmd, _ in entries],
            [
                (3, "dune build @install"),
                (4, 'export PATH="$PWD/_build/install/default/bin:$PATH"'),
                (8, "invargent  examples/binary_upper_bound.gadt"),
                (11, "invargent -inform examples/avl_tree.gadt"),
            ],
        )

    def test_transcript_run_failure_reports_manual_source_line(self):
        blocks = vt.extract_code_blocks(SAMPLE_MANUAL)
        with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
            root = Path(tmp)
            examples = root / "examples"
            examples.mkdir()
            (examples / "binary_upper_bound.gadt").write_text("", encoding="utf-8")
            (examples / "avl_tree.gadt").write_text("", encoding="utf-8")
            scratch = root / "scratch"
            scratch.mkdir()

            def fake_run(args, cwd):
                if args[-1] == "examples/binary_upper_bound.gadt":
                    return subprocess.CompletedProcess(
                        args, 0, "Generated file binary_upper_bound.gadti\n"
                    )
                return subprocess.CompletedProcess(args, 2, "unexpected failure\n")

            with mock.patch.object(vt, "run", side_effect=fake_run):
                with self.assertRaises(SystemExit) as ctx:
                    vt.check_transcripts(
                        blocks, "invargent", examples, scratch,
                        source_name="invargent-manual.tex",
                    )
            self.assertTrue(
                str(ctx.exception).startswith("invargent-manual.tex:11: "),
                str(ctx.exception),
            )

    def test_bsearch_mismatch_names_the_signature_line(self):
        blocks = [
            (4, 'external let compare : t\n  "compare"\nlet bsearch key vec = ()\n'),
            (12, "val bsearch : t\n"),
        ]
        comparator = subprocess.CompletedProcess(["ocaml"], 0, "")
        matched = subprocess.CompletedProcess(
            ["invargent"], 0, "val bsearch : t\nInvarGenT: Generated file bsearch.gadti\n")
        wrong = subprocess.CompletedProcess(["invargent"], 0, "wrong signature\n")
        # The displayed program runs first, then the annotated example, and
        # both compare their output with the signature displayed at line 12.
        for source, runs in (
            ("bsearch.gadt", [comparator, wrong]),
            ("liquid_bsearch2_harder4_annotated_inplace.gadt", [comparator, matched, wrong]),
        ):
            with self.subTest(source=source), \
                    tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
                root = Path(tmp)
                examples = root / "examples"
                examples.mkdir()
                (examples / "liquid_bsearch2_harder4_annotated_inplace.gadt").touch()
                with mock.patch.object(vt, "run", side_effect=runs):
                    with self.assertRaisesRegex(
                            SystemExit,
                            rf"^manual\.tex:12: invargent -inform {re.escape(source)} exited 0"):
                        vt.check_bsearch(blocks, "invargent", examples, root,
                                         source_name="manual.tex")

    def test_unrecognized_transcript_and_timeout_report_manual_source_line(self):
        bad_manual = (
            "\\begin{code}\n"
            "$ dune build @install\n"
            "$ export PATH=\"$PWD/_build/install/default/bin:$PATH\"\n"
            "$ invargent examples/not_in_allowlist.gadt\n"
            "some output\n"
            "\\end{code}\n"
        )
        blocks = vt.extract_code_blocks(bad_manual)
        with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
            root = Path(tmp)
            with self.assertRaises(SystemExit) as ctx:
                vt.check_transcripts(
                    blocks, "invargent", root, root, source_name="invargent-manual.tex"
                )
        self.assertTrue(
            str(ctx.exception).startswith("invargent-manual.tex:4: "),
            str(ctx.exception),
        )

        blocks_ok = vt.extract_code_blocks(SAMPLE_MANUAL)
        with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
            root = Path(tmp)
            examples = root / "examples"
            examples.mkdir()
            (examples / "binary_upper_bound.gadt").write_text("", encoding="utf-8")
            scratch = root / "scratch"
            scratch.mkdir()
            with mock.patch.object(
                vt, "run", return_value=subprocess.CompletedProcess(["invargent"], 124, "")
            ):
                with self.assertRaises(SystemExit) as ctx:
                    vt.check_transcripts(
                        blocks_ok, "invargent", examples, scratch,
                        source_name="invargent-manual.tex",
                    )
        self.assertTrue(
            str(ctx.exception).startswith("invargent-manual.tex:8: "),
            str(ctx.exception),
        )

    def test_setup_mismatch_and_missing_setup_report_exact_line_or_missing_entry(self):
        wrong_second = (
            "Intro.\n"
            "\\begin{code}\n"
            "$ dune build @install\n"
            "$ export PATH=\"$PWD/wrong:$PATH\"\n"
            "\\end{code}\n"
        )
        with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
            root = Path(tmp)
            with self.assertRaises(SystemExit) as ctx:
                vt.check_transcripts(
                    vt.extract_code_blocks(wrong_second),
                    "invargent", root, root, source_name="invargent-manual.tex",
                )
        self.assertTrue(
            str(ctx.exception).startswith("invargent-manual.tex:4: "),
            str(ctx.exception),
        )

        missing_second = (
            "\\begin{code}\n"
            "$ dune build @install\n"
            "\\end{code}\n"
        )
        with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
            root = Path(tmp)
            with self.assertRaises(SystemExit) as ctx:
                vt.check_transcripts(
                    vt.extract_code_blocks(missing_second),
                    "invargent", root, root, source_name="invargent-manual.tex",
                )
        self.assertIn("Missing documented setup transcript", str(ctx.exception))
        self.assertIn("export PATH=", str(ctx.exception))

    def test_malformed_and_empty_transcript_commands_report_manual_source_line(self):
        cases = [
            (
                "unmatched quote",
                '$ invargent "examples/avl_tree.gadt\nsome output\n',
                "Malformed transcript command",
            ),
            (
                "dangling escape",
                "$ invargent examples/avl_tree.gadt \\\n",
                "Malformed transcript command",
            ),
            (
                "empty prompt",
                "$ \nsome output\n",
                "Empty transcript command",
            ),
        ]
        for label, bad_entry, expected_msg in cases:
            with self.subTest(case=label):
                manual = (
                    "\\begin{code}\n"
                    "$ dune build @install\n"
                    "$ export PATH=\"$PWD/_build/install/default/bin:$PATH\"\n"
                    + bad_entry
                    + "\\end{code}\n"
                )
                with tempfile.TemporaryDirectory(prefix="invargent-vt-") as tmp:
                    root = Path(tmp)
                    with self.assertRaises(SystemExit) as ctx:
                        vt.check_transcripts(
                            vt.extract_code_blocks(manual),
                            "invargent", root, root, source_name="invargent-manual.tex",
                        )
                self.assertTrue(
                    str(ctx.exception).startswith("invargent-manual.tex:4: "),
                    str(ctx.exception),
                )
                self.assertIn(expected_msg, str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
