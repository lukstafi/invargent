#!/usr/bin/env python3
"""Unit tests for doc/check_api_index.py."""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_api_index  # noqa: E402


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _build_valid_tree(root: Path, lib_hash: str = "c32d1b4d57ae") -> None:
    """Create a minimal valid odoc HTML tree with unwrapped and wrapped libraries."""
    (root / "odoc.support").mkdir(parents=True, exist_ok=True)
    _write(
        root / "index.html",
        '<html><body><a href="invargent/index.html">invargent</a></body></html>',
    )
    _write(
        root / f"invargent_shared@{lib_hash}" / "Terms" / "index.html",
        "<html><body>Terms</body></html>",
    )
    # Deeper submodule should not be required directly in invargent/index.html.
    _write(
        root / f"invargent_shared@{lib_hash}" / "Terms" / "Sub" / "index.html",
        "<html><body>Sub</body></html>",
    )
    # Wrapped library with root module, one submodule, and a non-module module-type dir.
    _write(
        root / f"invargent_search@{lib_hash}" / "Invargent_search" / "index.html",
        "<html><body>Invargent_search</body></html>",
    )
    _write(
        root
        / f"invargent_search@{lib_hash}"
        / "Invargent_search"
        / "Search"
        / "index.html",
        "<html><body>Search</body></html>",
    )
    _write(
        root
        / f"invargent_search@{lib_hash}"
        / "Invargent_search"
        / "module-type-S"
        / "index.html",
        "<html><body>S</body></html>",
    )
    _write(
        root / "invargent" / "index.html",
        f"""<!DOCTYPE html>
<html><body>
  <nav class="odoc-nav"><a href="../index.html">Index</a></nav>
  <header><h1 id="api"><a href="#api"></a>API</h1></header>
  <div class="odoc-content">
    <h2 id="sec-(shared)"><a href="#sec-(shared)"></a>Shared</h2>
    <ul>
      <li><a href="../invargent_shared@{lib_hash}/Terms/index.html">Terms</a></li>
      <li><a href="../invargent_search@{lib_hash}/Invargent_search/index.html">Invargent_search</a></li>
      <li><a href="../invargent_search@{lib_hash}/Invargent_search/Search/index.html">Search</a></li>
    </ul>
  </div>
</body></html>
""",
    )


class TestCheckApiIndex(unittest.TestCase):
    def test_valid_tree_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            errors, checked_links, required_pages = check_api_index.check_api_index(
                root
            )
            self.assertEqual(errors, [])
            self.assertEqual(required_pages, 3)
            self.assertEqual(checked_links, 7)

    def test_hash_change_is_caught(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root, lib_hash="deadbeef0000")
            # Rewrite invargent/index.html with stale hash.
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "deadbeef0000", "c32d1b4d57ae"
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(
                any("broken link" in e and "c32d1b4d57ae" in e for e in errors),
                errors,
            )
            self.assertTrue(
                any(
                    "does not link to private library page" in e
                    and "deadbeef0000" in e
                    for e in errors
                ),
                errors,
            )

    def test_missing_package_index_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            (root / "invargent" / "index.html").unlink()
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(
                any("missing package index" in e for e in errors), errors
            )

    def test_missing_unwrapped_module_link_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(
                root / "invargent_shared@c32d1b4d57ae" / "Holes" / "index.html",
                "<html><body>Holes</body></html>",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("invargent_shared@c32d1b4d57ae/Holes/index.html", errors[0])

    def test_missing_wrapped_submodule_link_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(
                root
                / "invargent_search@c32d1b4d57ae"
                / "Invargent_search"
                / "Phase"
                / "index.html",
                "<html><body>Phase</body></html>",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn(
                "invargent_search@c32d1b4d57ae/Invargent_search/Phase/index.html",
                errors[0],
            )

    def test_unexpected_top_level_dir_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            (root / "invargent_shared-newhash").mkdir()
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(
                any("unexpected top-level directory" in e for e in errors), errors
            )

    def test_no_private_libraries_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "odoc.support").mkdir()
            _write(
                root / "index.html",
                '<a href="invargent/index.html">invargent</a>',
            )
            _write(
                root / "invargent" / "index.html",
                '<div class="odoc-content"></div>',
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(
                any("no private-library directories" in e for e in errors), errors
            )

    def test_path_escaping_root_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            parent = Path(tmp)
            secret = parent / "outside.html"
            _write(secret, "outside")
            root = parent / "_html"
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "</ul>", '<li><a href="../../outside.html">escape</a></li></ul>'
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("escapes" in e for e in errors), errors)

    def test_directory_link_instead_of_file_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "Terms/index.html", "Terms/"
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("trailing slash" in e for e in errors), errors)

    def test_file_link_with_trailing_slash_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "Terms/index.html", "Terms/index.html/"
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("trailing slash" in e for e in errors), errors)
            self.assertTrue(
                any("does not link to private library page" in e for e in errors),
                errors,
            )

    def test_terminal_dot_segment_is_rejected(self) -> None:
        for bad_target in (
            "Terms/index.html/.",
            "Terms/index.html/..",
            "Terms/index.html/%2e",
        ):
            with self.subTest(bad_target=bad_target):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _build_valid_tree(root)
                    pkg = root / "invargent" / "index.html"
                    pkg.write_text(
                        pkg.read_text(encoding="utf-8").replace(
                            "Terms/index.html", bad_target
                        ),
                        encoding="utf-8",
                    )
                    errors, _, _ = check_api_index.check_api_index(root)
                    self.assertTrue(
                        any("terminal dot segment" in e for e in errors), errors
                    )
                    self.assertTrue(
                        any(
                            "does not link to private library page" in e
                            and "Terms/index.html" in e
                            for e in errors
                        ),
                        errors,
                    )

    def test_encoded_slash_is_rejected(self) -> None:
        for bad_target in (
            "Terms%2Findex.html",
            "Terms%2findex.html",
            "Terms%5Cindex.html",
        ):
            with self.subTest(bad_target=bad_target):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _build_valid_tree(root)
                    pkg = root / "invargent" / "index.html"
                    pkg.write_text(
                        pkg.read_text(encoding="utf-8").replace(
                            "Terms/index.html", bad_target
                        ),
                        encoding="utf-8",
                    )
                    errors, _, _ = check_api_index.check_api_index(root)
                    self.assertTrue(
                        any("disallowed path separator" in e for e in errors), errors
                    )
                    self.assertTrue(
                        any(
                            "does not link to private library page" in e
                            and "Terms/index.html" in e
                            for e in errors
                        ),
                        errors,
                    )

    def test_empty_path_segment_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "Terms/index.html", "Terms//index.html"
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("empty path segment" in e for e in errors), errors)
            self.assertTrue(
                any(
                    "does not link to private library page" in e
                    and "Terms/index.html" in e
                    for e in errors
                ),
                errors,
            )

    def test_non_leading_dot_segment_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "Terms/index.html", "Terms/index.html/../index.html"
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("non-leading dot segment" in e for e in errors), errors)
            self.assertTrue(
                any(
                    "does not link to private library page" in e
                    and "Terms/index.html" in e
                    for e in errors
                ),
                errors,
            )

    def test_broken_fragment_and_external_scheme_are_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "</ul>",
                    '<li><a href="#missing">bad</a>'
                    '<a href="https://example.com/">ext</a></li></ul>',
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("broken fragment #missing" in e for e in errors), errors)
            self.assertTrue(any("disallowed non-local href" in e for e in errors), errors)

    def test_link_outside_odoc_content_does_not_satisfy_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            pkg = root / "invargent" / "index.html"
            text = pkg.read_text(encoding="utf-8")
            # Move Terms link into nav outside odoc-content.
            text = text.replace(
                '<li><a href="../invargent_shared@c32d1b4d57ae/Terms/index.html">Terms</a></li>',
                "",
            ).replace(
                "</nav>",
                '<a href="../invargent_shared@c32d1b4d57ae/Terms/index.html">Terms</a></nav>',
            )
            pkg.write_text(text, encoding="utf-8")
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("Terms/index.html", errors[0])

    def test_empty_private_library_dir_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            (root / "invargent_empty@c32d1b4d57ae").mkdir()
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(
                any("has no module index.html pages" in e for e in errors), errors
            )

    def test_cross_page_fragment_is_checked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(
                root / "invargent_shared@c32d1b4d57ae" / "Terms" / "index.html",
                '<html><body><h2 id="formulas">Formulas</h2></body></html>',
            )
            pkg = root / "invargent" / "index.html"
            text = pkg.read_text(encoding="utf-8")
            # Valid cross-page fragment passes.
            pkg.write_text(
                text.replace(
                    "</ul>",
                    '<li><a href="../invargent_shared@c32d1b4d57ae/Terms/index.html#formulas">F</a></li></ul>',
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertEqual(errors, [])

            # Broken cross-page fragment fails.
            pkg.write_text(
                text.replace(
                    "</ul>",
                    '<li><a href="../invargent_shared@c32d1b4d57ae/Terms/index.html#nope">F</a></li></ul>',
                ),
                encoding="utf-8",
            )
            errors, _, _ = check_api_index.check_api_index(root)
            self.assertTrue(any("broken fragment" in e for e in errors), errors)


if __name__ == "__main__":
    unittest.main()
