#!/usr/bin/env python3
"""Unit tests for doc/check_api_index.py.

The syntax check parses only this file and check_api_index.py as Python 3.8.
It checks syntax. Executing on Python 3.8 would also check runtime APIs.
"""

from __future__ import annotations

import ast
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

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
    def test_python_38_syntax(self) -> None:
        for path in (Path(__file__), Path(check_api_index.__file__)):
            with self.subTest(path=path.name):
                ast.parse(
                    path.read_text(encoding="utf-8"),
                    filename=str(path),
                    feature_version=(3, 8),
                )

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

    def test_parse_csexp_valid_and_malformed(self) -> None:
        raw = b"((4:root4:/tmp)(7:library((4:name3:foo)(5:local4:true))))"
        self.assertEqual(
            check_api_index.parse_csexp(raw),
            [["root", "/tmp"], ["library", [["name", "foo"], ["local", "true"]]]],
        )
        for bad in (
            b"",
            b"(",
            b")",
            b"(3:ab)",
            b"(+1:a)",
            b"(-1:a)",
            b"(1:a)extra",
            b"1:a1:b",
            b"abc",
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    check_api_index.parse_csexp(bad)

    def test_parse_workspace_libraries_filters_local_only(self) -> None:
        def atom(s: str) -> bytes:
            b = s.encode("utf-8")
            return f"{len(b)}:".encode("ascii") + b

        def sexp(obj: object) -> bytes:
            if isinstance(obj, str):
                return atom(obj)
            assert isinstance(obj, list)
            return b"(" + b"".join(sexp(x) for x in obj) + b")"

        payload = sexp(
            [
                ["root", "/repo"],
                ["build_context", "_build/default"],
                [
                    "library",
                    [
                        ["name", "invargent_shared"],
                        ["local", "true"],
                        [
                            "modules",
                            [
                                [
                                    ["name", "Terms"],
                                    ["cmt", ["_build/default/src/.invargent_shared.objs/byte/terms.cmt"]],
                                    ["cmti", []],
                                ],
                                [
                                    ["name", "Defs"],
                                    ["cmt", []],
                                    ["cmti", ["_build/default/src/.invargent_shared.objs/byte/defs.cmti"]],
                                ],
                            ],
                        ],
                    ],
                ],
                [
                    "library",
                    [
                        ["name", "invargent_search"],
                        ["local", "true"],
                        [
                            "modules",
                            [
                                [
                                    ["name", "Invargent_search"],
                                    ["cmt", ["_build/default/src/search/.invargent_search.objs/byte/invargent_search.cmt"]],
                                    ["cmti", []],
                                ],
                                [
                                    ["name", "Search"],
                                    ["cmt", ["_build/default/src/search/.invargent_search.objs/byte/invargent_search__Search.cmt"]],
                                    ["cmti", []],
                                ],
                            ],
                        ],
                    ],
                ],
                [
                    "library",
                    [
                        ["name", "unix"],
                        ["local", "false"],
                        ["modules", []],
                    ],
                ],
            ]
        )
        self.assertEqual(
            check_api_index.parse_workspace_libraries(payload),
            {
                "invargent_shared": {"Terms", "Defs"},
                "invargent_search": {"Invargent_search", "Invargent_search/Search"},
            },
        )

        dup = sexp(
            [
                [
                    "library",
                    [["name", "dup"], ["local", "true"], ["modules", []]],
                ],
                [
                    "library",
                    [["name", "dup"], ["local", "true"], ["modules", []]],
                ],
            ]
        )
        with self.assertRaises(ValueError):
            check_api_index.parse_workspace_libraries(dup)

    def test_detect_dune_workspace(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp).resolve()
            html_root = ws / "_build" / "default" / "_doc" / "_html"
            html_root.mkdir(parents=True)
            # Without dune-project, no workspace is detected.
            self.assertIsNone(check_api_index.detect_dune_workspace(html_root))

            _write(ws / "dune-project", "(lang dune 3.0)\n")
            self.assertEqual(
                check_api_index.detect_dune_workspace(html_root), (ws, "default")
            )

            custom_html = ws / "_build" / "alt" / "_doc" / "_html"
            custom_html.mkdir(parents=True)
            self.assertEqual(
                check_api_index.detect_dune_workspace(custom_html), (ws, "alt")
            )

            standalone = ws / "site" / "_html"
            standalone.mkdir(parents=True)
            self.assertIsNone(check_api_index.detect_dune_workspace(standalone))

    def test_stale_deleted_library_and_moved_modules_handled(self) -> None:
        ws_libs = {
            "invargent_shared": {"Terms"},
            "invargent_search": {"Invargent_search", "Invargent_search/Search"},
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            # Stale deleted library with page, empty stale deleted library,
            # stale unwrapped module, and stale wrapped submodule.
            _write(
                root / "invargent_old@c32d1b4d57ae" / "Legacy" / "index.html",
                "<html><body>Legacy</body></html>",
            )
            (root / "invargent_empty_old@c32d1b4d57ae").mkdir()
            _write(
                root / "invargent_shared@c32d1b4d57ae" / "MovedOut" / "index.html",
                "<html><body>MovedOut</body></html>",
            )
            _write(
                root
                / "invargent_search@c32d1b4d57ae"
                / "Invargent_search"
                / "MovedSub"
                / "index.html",
                "<html><body>MovedSub</body></html>",
            )

            stale: list[str] = []
            errors, _, required_pages = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, stale_out=stale
            )
            self.assertEqual(errors, [])
            self.assertEqual(required_pages, 3)
            self.assertEqual(
                stale,
                [
                    "invargent_empty_old@c32d1b4d57ae/",
                    "invargent_old@c32d1b4d57ae/Legacy/index.html",
                    "invargent_search@c32d1b4d57ae/Invargent_search/MovedSub/index.html",
                    "invargent_shared@c32d1b4d57ae/MovedOut/index.html",
                ],
            )

            # With --fail-on-stale (CI mode), every stale entry fails closed.
            strict_errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, fail_on_stale=True
            )
            self.assertEqual(len(strict_errors), 4, strict_errors)
            self.assertTrue(
                all("stale private library entry" in e and "dune clean" in e for e in strict_errors),
                strict_errors,
            )

            # A real missing live module still fails even while stale entries exist.
            ws_libs_with_holes = {
                "invargent_shared": {"Terms", "Holes"},
                "invargent_search": {"Invargent_search", "Invargent_search/Search"},
            }
            _write(
                root / "invargent_shared@c32d1b4d57ae" / "Holes" / "index.html",
                "<html><body>Holes</body></html>",
            )
            missing_errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs_with_holes
            )
            self.assertEqual(len(missing_errors), 1, missing_errors)
            self.assertIn("Holes/index.html", missing_errors[0])

    def test_unwrapped_and_wrapped_layout_switch_both_link_outcomes(self) -> None:
        ws_libs = {
            "invargent_shared": {"Terms"},
            "invargent_search": {"Invargent_search", "Invargent_search/Search"},
        }
        # 1. Library switched from unwrapped to wrapped: stale top-level Search/index.html
        # sits beside live Invargent_search/Search/index.html.
        stale_top_rel = "invargent_search@c32d1b4d57ae/Search/index.html"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(root / stale_top_rel, "<html><body>stale top-level Search</body></html>")

            # Outcome A: old link removed -> default passes with stale entry recorded;
            # --fail-on-stale fails closed advising `dune clean`.
            stale: list[str] = []
            errors, _, required_pages = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, stale_out=stale
            )
            self.assertEqual(errors, [])
            self.assertEqual(required_pages, 3)
            self.assertEqual(stale, [stale_top_rel])

            strict_errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, fail_on_stale=True
            )
            self.assertEqual(len(strict_errors), 1, strict_errors)
            self.assertIn(stale_top_rel, strict_errors[0])
            self.assertIn("dune clean", strict_errors[0])

            # Outcome B: old link kept -> both default and --fail-on-stale fail closed.
            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "</ul>", f'<li><a href="../{stale_top_rel}">old Search</a></li></ul>'
                ),
                encoding="utf-8",
            )
            for fail_on_stale in (False, True):
                with self.subTest(fail_on_stale=fail_on_stale):
                    link_errors, _, _ = check_api_index.check_api_index(
                        root, workspace_libraries=ws_libs, fail_on_stale=fail_on_stale
                    )
                    self.assertTrue(
                        any(
                            "links to stale private library page" in e
                            and stale_top_rel in e
                            for e in link_errors
                        ),
                        link_errors,
                    )

        # 2. Library switched from wrapped to unwrapped: stale Invargent_shared/Terms/index.html
        # sits beside live Terms/index.html.
        stale_wrapped_root = "invargent_shared@c32d1b4d57ae/Invargent_shared/index.html"
        stale_wrapped_sub = "invargent_shared@c32d1b4d57ae/Invargent_shared/Terms/index.html"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(root / stale_wrapped_root, "<html><body>stale root</body></html>")
            _write(root / stale_wrapped_sub, "<html><body>stale sub</body></html>")

            stale = []
            errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, stale_out=stale
            )
            self.assertEqual(errors, [])
            self.assertEqual(stale, [stale_wrapped_root, stale_wrapped_sub])

            pkg = root / "invargent" / "index.html"
            pkg.write_text(
                pkg.read_text(encoding="utf-8").replace(
                    "</ul>",
                    f'<li><a href="../{stale_wrapped_sub}">old wrapped Terms</a></li></ul>',
                ),
                encoding="utf-8",
            )
            link_errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs, fail_on_stale=True
            )
            self.assertTrue(
                any(
                    "links to stale private library page" in e
                    and stale_wrapped_sub in e
                    for e in link_errors
                ),
                link_errors,
            )

    def test_link_to_stale_page_fails_closed(self) -> None:
        ws_libs = {
            "invargent_shared": {"Terms"},
            "invargent_search": {"Invargent_search", "Invargent_search/Search"},
        }
        cases = [
            (
                "deleted_lib",
                "invargent_old@c32d1b4d57ae/Legacy/index.html",
            ),
            (
                "moved_unwrapped",
                "invargent_shared@c32d1b4d57ae/MovedOut/index.html",
            ),
            (
                "moved_wrapped_sub",
                "invargent_search@c32d1b4d57ae/Invargent_search/MovedSub/index.html",
            ),
        ]
        for label, rel in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _build_valid_tree(root)
                    _write(root / rel, "<html><body>stale</body></html>")
                    pkg = root / "invargent" / "index.html"
                    pkg.write_text(
                        pkg.read_text(encoding="utf-8").replace(
                            "</ul>", f'<li><a href="../{rel}">stale</a></li></ul>'
                        ),
                        encoding="utf-8",
                    )
                    stale: list[str] = []
                    errors, _, _ = check_api_index.check_api_index(
                        root, workspace_libraries=ws_libs, stale_out=stale
                    )
                    self.assertTrue(
                        any("links to stale private library page" in e and rel in e for e in errors),
                        errors,
                    )
                    self.assertNotIn(rel, stale)

    def test_multiple_hashes_for_live_library_fails_closed(self) -> None:
        ws_libs = {
            "invargent_shared": {"Terms"},
            "invargent_search": {"Invargent_search", "Invargent_search/Search"},
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            _write(
                root / "invargent_shared@deadbeef0000" / "Terms" / "index.html",
                "<html><body>Terms</body></html>",
            )
            errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries=ws_libs
            )
            self.assertTrue(
                any(
                    "multiple hashed directories" in e and "dune clean" in e
                    for e in errors
                ),
                errors,
            )

    def test_only_stale_libraries_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_valid_tree(root)
            errors, _, _ = check_api_index.check_api_index(
                root, workspace_libraries={"other_lib": {"Mod"}}
            )
            self.assertTrue(
                any("no current private-library directories" in e for e in errors),
                errors,
            )

    def test_cli_reports_stale_note_and_no_dune_hint(self) -> None:
        ws_libs = {
            "invargent_shared": {"Terms"},
            "invargent_search": {"Invargent_search", "Invargent_search/Search"},
        }
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp)
            _write(ws / "dune-project", "(lang dune 3.0)\n")
            html_root = ws / "_build" / "default" / "_doc" / "_html"
            _build_valid_tree(html_root)
            _write(
                html_root / "invargent_old@c32d1b4d57ae" / "Legacy" / "index.html",
                "<html><body>Legacy</body></html>",
            )

            # With auto-detected workspace: passes with a NOTE advising `dune clean`.
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(
                check_api_index, "load_workspace_libraries", return_value=ws_libs
            ):
                with mock.patch.object(sys, "stdout", out), mock.patch.object(
                    sys, "stderr", err
                ):
                    rc = check_api_index.main([str(html_root)])
            self.assertEqual(rc, 0, err.getvalue())
            self.assertIn("OK:", out.getvalue())
            self.assertIn("NOTE: ignored 1 stale", err.getvalue())
            self.assertIn("dune clean", err.getvalue())

            # With --fail-on-stale: fails on the stale entry.
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(
                check_api_index, "load_workspace_libraries", return_value=ws_libs
            ):
                with mock.patch.object(sys, "stdout", out), mock.patch.object(
                    sys, "stderr", err
                ):
                    rc = check_api_index.main(["--fail-on-stale", str(html_root)])
            self.assertEqual(rc, 1)
            self.assertIn("stale private library entry", err.getvalue())

            # With --no-dune: fails and prints a HINT mentioning `dune clean`.
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(sys, "stdout", out), mock.patch.object(
                sys, "stderr", err
            ):
                rc = check_api_index.main(["--no-dune", str(html_root)])
            self.assertEqual(rc, 1)
            self.assertIn("does not link to private library page", err.getvalue())
            self.assertIn("HINT:", err.getvalue())
            self.assertIn("dune clean", err.getvalue())

            # --fail-on-stale without a detected workspace fails closed.
            standalone = ws / "copied_html"
            _build_valid_tree(standalone)
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(sys, "stdout", out), mock.patch.object(
                sys, "stderr", err
            ):
                rc = check_api_index.main(["--fail-on-stale", str(standalone)])
            self.assertEqual(rc, 1)
            self.assertIn("--fail-on-stale requires Dune workspace", err.getvalue())

            # --fail-on-stale with --no-dune is rejected by argument parsing.
            with mock.patch.object(sys, "stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    check_api_index.main(["--fail-on-stale", "--no-dune", str(html_root)])
            self.assertEqual(cm.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
