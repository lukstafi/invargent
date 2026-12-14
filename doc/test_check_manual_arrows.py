"""Unit tests for doc/check_manual_arrows.py."""

from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_manual_arrows as cma


TABLE_ROWS = (
    "value constructor datacons Cons : all n a. a * List(a,n) --> List(a,n+1) "
    "datacons Cons : ∀n,a. a * List(a,n) ⟶ List(a,n+1) "
    "type List += Cons : all n a. a * List(a,n) --> List(a,n+1)"
)
GOOD_TEXT = f"{cma.TABLE_START_ANCHOR} {TABLE_ROWS} {cma.TABLE_END_ANCHOR}"


class CheckManualArrowsTest(unittest.TestCase):
    def test_accepts_copyable_arrows_and_rejects_degraded_or_ligature(self):
        self.assertEqual(cma.missing_arrows(GOOD_TEXT), [])
        degraded = GOOD_TEXT.replace("⟶", "\u2212\u2192")
        self.assertEqual(cma.missing_arrows(degraded), ["Unicode datacons Cons arrow (⟶)"])
        self.assertIsNotNone(cma.DEGRADED_ARROW_PATTERN.search(cma.extract_syntax_table(degraded)))
        en_dash = GOOD_TEXT.replace("-->", "\u2013>", 1)
        self.assertEqual(cma.missing_arrows(en_dash), ["ASCII datacons Cons arrow (-->)"])
        # A valid copy outside the syntax-summary table must not mask a broken row inside it.
        masked = (
            "Tutorial repeat: datacons Cons : all n a. a * List(a,n) --> List(a,n+1) "
            + en_dash
        )
        self.assertEqual(cma.missing_arrows(masked), ["ASCII datacons Cons arrow (-->)"])

    def test_negative_control_fails_closed_on_missing_anchor_or_missing_degradation(self):
        with tempfile.TemporaryDirectory(prefix="invargent-arrow-test-") as tmp:
            tex = Path(tmp) / "invargent-manual.tex"
            tex.write_text("no constructor row here\n", encoding="utf-8")
            with mock.patch.object(cma.shutil, "which", return_value="/usr/bin/latexmk"):
                with self.assertRaises(SystemExit) as ctx:
                    cma.run_negative_control(tex)
            self.assertIn("expected 1 occurrence", str(ctx.exception))

            tex.write_text(cma.SOURCE_UNICODE_ARROW + "\n", encoding="utf-8")
            with mock.patch.object(cma.shutil, "which", return_value="/usr/bin/latexmk"), \
                 mock.patch.object(cma.subprocess, "run"), \
                 mock.patch.object(cma, "extract_pdf_text", return_value=GOOD_TEXT):
                with self.assertRaises(SystemExit) as ctx:
                    cma.run_negative_control(tex)
            self.assertIn("did not fail", str(ctx.exception))

            degraded = GOOD_TEXT.replace("⟶", "\u2212\u2192")
            with mock.patch.object(cma.shutil, "which", return_value="/usr/bin/latexmk"), \
                 mock.patch.object(cma.subprocess, "run"), \
                 mock.patch.object(cma, "extract_pdf_text", return_value=degraded):
                cma.run_negative_control(tex)


if __name__ == "__main__":
    unittest.main()
