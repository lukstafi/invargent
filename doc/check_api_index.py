#!/usr/bin/env python3
"""Verify that the odoc module index links every private library page.

Run after `dune build @doc-private` against `_build/default/_doc/_html`.
Because `doc/index.mld` links into Dune's hashed private-library directories
by relative URL, this check catches both a change in Dune's directory hashing
or naming and any broken or missing module link.

Checked boundary (closed allowlist):
- `<html_root>/index.html`: must exist and link to `invargent/index.html`.
  Every `<a href>` must be a relative path (no scheme, host, query, leading
  `/`, trailing `/`, empty segment, encoded or literal separator inside a
  segment, encoded dot segment, or non-leading `.`/`..` segment) that stays
  inside `<html_root>` and resolves to a regular file.
- `<html_root>/invargent/index.html`: must exist and contain a
  `<div class="odoc-content">` element. Every `<a href>` must be either a
  same-page `#fragment` whose `id` is defined on the page, or a relative path
  (same segment rules) that stays inside `<html_root>`, resolves to a regular
  file, and (when a `#fragment` is present) targets an `id` defined in that
  file.
- Direct child directories of `<html_root>`: only `invargent`, `odoc.support`,
  and private-library directories matching `<lib>@<hex>` are allowed; any other
  directory fails closed. At least one private-library directory must exist.
- Inside each `<lib>@<hex>` directory: every direct `<Mod>/index.html` page
  must be linked from `<div class="odoc-content">` of `invargent/index.html`,
  and each private-library directory must contain at least one such page. For a
  wrapped library whose root module `<Lib>` (`lib[0].upper() + lib[1:]`) has an
  `index.html`, every direct child module page `<Lib>/<Sub>/index.html`
  (excluding `module-type-*`, `class-*`, and `class-type-*` directories) must
  also be linked from `<div class="odoc-content">`.

Deliberately not checked:
- Links inside odoc-generated module pages (such as odoc's `Up` breadcrumb
  `../index.html` in unwrapped private libraries, which Dune does not build) or
  submodules nested deeper than a library's top-level modules.
- Static assets under `odoc.support/`.
- External URLs (disallowed on the checked index pages).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit


ALLOWED_NON_PRIVATE_DIRS = frozenset({"invargent", "odoc.support"})
PRIVATE_LIB_DIR_RE = re.compile(r"^([A-Za-z0-9_]+)@([0-9a-f]+)$")
NON_MODULE_CHILD_PREFIXES = ("module-type-", "class-", "class-type-")


@dataclass
class ParsedPage:
    hrefs: list[tuple[str, bool]] = field(default_factory=list)
    ids: set[str] = field(default_factory=set)
    saw_odoc_content: bool = False


class _IndexHTMLParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.page = ParsedPage()
        self._content_depth = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = dict(attrs)
        elem_id = attr_map.get("id")
        if elem_id:
            self.page.ids.add(elem_id)

        if tag == "div":
            if self._content_depth > 0:
                self._content_depth += 1
            else:
                classes = (attr_map.get("class") or "").split()
                if "odoc-content" in classes:
                    self._content_depth = 1
                    self.page.saw_odoc_content = True
        elif tag == "a" and "href" in attr_map:
            href = attr_map["href"]
            if href is not None:
                self.page.hrefs.append((href, self._content_depth > 0))

    def handle_endtag(self, tag: str) -> None:
        if tag == "div" and self._content_depth > 0:
            self._content_depth -= 1


def parse_html_page(path: Path) -> ParsedPage:
    parser = _IndexHTMLParser()
    parser.feed(path.read_text(encoding="utf-8"))
    parser.close()
    return parser.page


def _resolve_local_href(
    href: str,
    page_path: Path,
    html_root: Path,
    page_ids: set[str],
    allow_same_page_fragment: bool,
) -> tuple[Path | None, str | None]:
    """Validate and resolve one href. Returns (resolved_file_or_None, error_or_None)."""
    if not href:
        return None, f"{page_path.relative_to(html_root)}: empty href"

    parsed = urlsplit(href)
    if parsed.scheme or parsed.netloc:
        return (
            None,
            f"{page_path.relative_to(html_root)}: disallowed non-local href {href!r}",
        )
    if parsed.query:
        return (
            None,
            f"{page_path.relative_to(html_root)}: disallowed query in href {href!r}",
        )

    if not parsed.path:
        if not allow_same_page_fragment or not parsed.fragment:
            return (
                None,
                f"{page_path.relative_to(html_root)}: invalid fragment href {href!r}",
            )
        frag = parsed.fragment
        if frag not in page_ids and unquote(frag) not in page_ids:
            return (
                None,
                f"{page_path.relative_to(html_root)}: broken fragment #{frag}",
            )
        return None, None

    raw_path = parsed.path
    if raw_path.startswith("/"):
        return (
            None,
            f"{page_path.relative_to(html_root)}: absolute path href {href!r} is not relocatable",
        )
    if raw_path.endswith("/"):
        return (
            None,
            f"{page_path.relative_to(html_root)}: trailing slash in href {href!r} (link the HTML file directly)",
        )

    raw_segments = raw_path.split("/")
    decoded_segments: list[str] = []
    seen_real_segment = False
    for idx, raw_seg in enumerate(raw_segments):
        if not raw_seg:
            return (
                None,
                f"{page_path.relative_to(html_root)}: empty path segment in href {href!r}",
            )
        decoded_seg = unquote(raw_seg)
        if "/" in decoded_seg or "\\" in decoded_seg:
            return (
                None,
                f"{page_path.relative_to(html_root)}: disallowed path separator in segment of href {href!r}",
            )
        if decoded_seg in (".", ".."):
            if idx == len(raw_segments) - 1:
                return (
                    None,
                    f"{page_path.relative_to(html_root)}: terminal dot segment in href {href!r}",
                )
            if raw_seg != decoded_seg:
                return (
                    None,
                    f"{page_path.relative_to(html_root)}: encoded dot segment in href {href!r}",
                )
            if seen_real_segment:
                return (
                    None,
                    f"{page_path.relative_to(html_root)}: non-leading dot segment in href {href!r}",
                )
        else:
            seen_real_segment = True
        decoded_segments.append(decoded_seg)

    resolved = page_path.parent.joinpath(*decoded_segments).resolve()
    try:
        resolved.relative_to(html_root)
    except ValueError:
        return (
            None,
            f"{page_path.relative_to(html_root)}: href {href!r} escapes {html_root}",
        )
    if not resolved.is_file():
        return (
            None,
            f"{page_path.relative_to(html_root)}: broken link {href!r}",
        )
    if parsed.fragment:
        target_page = parse_html_page(resolved)
        frag = parsed.fragment
        if frag not in target_page.ids and unquote(frag) not in target_page.ids:
            return (
                None,
                f"{page_path.relative_to(html_root)}: broken fragment in {href!r}",
            )
    return resolved, None


def _enumerate_library_pages(lib_dir: Path, lib_name: str) -> list[Path]:
    """Return all required module index.html files inside one <lib>@<hex> dir."""
    pages: list[Path] = []
    wrapped_root_name = lib_name[0].upper() + lib_name[1:]

    for child in sorted(lib_dir.iterdir(), key=lambda p: p.name):
        if not child.is_dir():
            continue
        child_index = child / "index.html"
        if not child_index.is_file():
            continue
        pages.append(child_index.resolve())

        if child.name == wrapped_root_name:
            for sub in sorted(child.iterdir(), key=lambda p: p.name):
                if not sub.is_dir():
                    continue
                if sub.name.startswith(NON_MODULE_CHILD_PREFIXES):
                    continue
                sub_index = sub / "index.html"
                if sub_index.is_file():
                    pages.append(sub_index.resolve())

    return pages


def check_api_index(html_root: Path) -> tuple[list[str], int, int]:
    """Check the generated odoc HTML tree.

    Returns (errors, checked_links, required_private_pages).
    """
    errors: list[str] = []
    checked_links = 0

    if not html_root.is_dir():
        return [f"HTML root does not exist or is not a directory: {html_root}"], 0, 0

    root = html_root.resolve()
    top_index = root / "index.html"
    pkg_index = root / "invargent" / "index.html"

    if not top_index.is_file():
        errors.append(f"missing top-level index: {top_index}")
    if not pkg_index.is_file():
        errors.append(f"missing package index: {pkg_index}")
    if errors:
        return errors, 0, 0

    # 1. Top-level index.html must link to invargent/index.html and have no broken links.
    top_page = parse_html_page(top_index)
    top_targets: set[Path] = set()
    for href, _ in top_page.hrefs:
        checked_links += 1
        target, err = _resolve_local_href(
            href, top_index, root, top_page.ids, allow_same_page_fragment=False
        )
        if err:
            errors.append(err)
        elif target is not None:
            top_targets.add(target)

    if pkg_index.resolve() not in top_targets:
        errors.append("index.html does not link to invargent/index.html")

    # 2. Package index invargent/index.html must have odoc-content and only valid local links.
    pkg_page = parse_html_page(pkg_index)
    if not pkg_page.saw_odoc_content:
        errors.append("invargent/index.html is missing <div class=\"odoc-content\">")

    content_targets: set[Path] = set()
    for href, in_content in pkg_page.hrefs:
        checked_links += 1
        target, err = _resolve_local_href(
            href, pkg_index, root, pkg_page.ids, allow_same_page_fragment=True
        )
        if err:
            errors.append(err)
        elif in_content and target is not None:
            content_targets.add(target)

    # 3. Discover every private library directory and verify complete coverage.
    private_lib_dirs: list[tuple[Path, str]] = []
    for entry in sorted(root.iterdir(), key=lambda p: p.name):
        if not entry.is_dir():
            continue
        if entry.name in ALLOWED_NON_PRIVATE_DIRS:
            continue
        match = PRIVATE_LIB_DIR_RE.match(entry.name)
        if not match:
            errors.append(
                f"unexpected top-level directory in {html_root}: {entry.name!r} "
                "(expected 'invargent', 'odoc.support', or '<lib>@<hex>')"
            )
            continue
        private_lib_dirs.append((entry, match.group(1)))

    if not private_lib_dirs:
        errors.append(
            f"no private-library directories (<lib>@<hex>) found under {html_root}; "
            "run `dune build @doc-private`"
        )
        return errors, checked_links, 0

    required_pages: list[Path] = []
    for lib_dir, lib_name in private_lib_dirs:
        lib_pages = _enumerate_library_pages(lib_dir, lib_name)
        if not lib_pages:
            errors.append(
                f"private library directory has no module index.html pages: {lib_dir.name}"
            )
            continue
        required_pages.extend(lib_pages)

    for page in required_pages:
        if page not in content_targets:
            rel = page.relative_to(root).as_posix()
            errors.append(
                f"invargent/index.html does not link to private library page: ../{rel}"
            )

    return errors, checked_links, len(required_pages)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify that the odoc module index links every private library page."
    )
    parser.add_argument(
        "html_root",
        nargs="?",
        default="_build/default/_doc/_html",
        help="Path to Dune's odoc HTML root (default: _build/default/_doc/_html).",
    )
    args = parser.parse_args(argv)

    errors, checked_links, required_pages = check_api_index(Path(args.html_root))
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    print(
        f"OK: verified {checked_links} links and {required_pages} private library pages "
        f"under {args.html_root}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
