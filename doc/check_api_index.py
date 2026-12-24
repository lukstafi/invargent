#!/usr/bin/env python3
"""Verify that the odoc module index links every private library page.

`dune build @api-index-check` builds `@doc-private` and runs this script on
`_build/default/_doc/_html`.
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
  directory fails closed. At least one live private-library directory must
  exist.
- Inside each live `<lib>@<hex>` directory: every live direct `<Mod>/index.html`
  page must be linked from `<div class="odoc-content">` of
  `invargent/index.html`, and each live private-library directory must contain
  at least one live page. For a wrapped library whose root module `<Lib>`
  (`lib[0].upper() + lib[1:]`) is live and has an `index.html`, every live
  direct child module page `<Lib>/<Sub>/index.html` (excluding `module-type-*`,
  `class-*`, and `class-type-*` directories) must also be linked from
  `<div class="odoc-content">`.
- Dune workspace reconciliation (active by default when `<html_root>` sits at
  `<workspace>/_build/<context>/_doc/_html` with `<workspace>/dune-project`, or
  when `--workspace-root` is given; disabled by `--no-dune`): queries
  `dune describe workspace --format=csexp --lang=0.1` for the current local
  libraries and each module's live odoc path (`<Mod>` for top-level/unwrapped
  modules and wrapped roots, `<Lib>/<Mod>` for wrapped submodules identified by
  `<lib>__<mod>` `.cmt`/`.cmti` stems). A `<lib>@<hex>` directory whose `<lib>`
  is not a current local library, or a page whose path under `<lib>@<hex>/` does
  not match a live module path (including stale top-level pages left after a
  library switches between unwrapped and wrapped), is classified as stale by one
  shared predicate used for both page discovery and link validation. Any link
  from `index.html` or `invargent/index.html` into a stale library or stale
  module path fails closed. Unlinked stale entries are ignored with a `NOTE`
  advising `dune clean`, or fail closed when `--fail-on-stale` is passed (as in
  CI). `--fail-on-stale` requires workspace reconciliation and fails closed if
  `--no-dune` is passed or no Dune workspace is detected or given via
  `--workspace-root`.
  Multiple `<lib>@<hex>` directories for the same live library fail closed.
  Failure to query Dune when a workspace is detected or requested fails closed.

Deliberately not checked:
- Links inside odoc-generated module pages (such as odoc's `Up` breadcrumb
  `../index.html` in unwrapped private libraries, which Dune does not build) or
  submodules nested deeper than a library's top-level modules.
- Static assets under `odoc.support/`.
- External URLs (disallowed on the checked index pages).
- Handwritten submodules defined inside a wrapped root `.ml` file rather than
  as separate compilation units are not listed separately by
  `dune describe workspace`; `--fail-on-stale` on CI's clean build ensures any
  unrecognized page under `_doc/_html` still fails closed.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from html.parser import HTMLParser
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.parse import unquote, urlsplit


ALLOWED_NON_PRIVATE_DIRS = frozenset({"invargent", "odoc.support"})
PRIVATE_LIB_DIR_RE = re.compile(r"^([A-Za-z0-9_]+)@([0-9a-f]+)$")
NON_MODULE_CHILD_PREFIXES = ("module-type-", "class-", "class-type-")
CSEXP_LEN_RE = re.compile(rb"^[0-9]+$")


def parse_csexp(data: bytes) -> object:
    """Parse one canonical S-expression without recursion."""
    if not data:
        raise ValueError("empty csexp input")

    stack: list[list[object]] = [[]]
    i = 0
    n = len(data)
    while i < n:
        byte = data[i : i + 1]
        if byte == b"(":
            stack.append([])
            i += 1
        elif byte == b")":
            if len(stack) == 1:
                raise ValueError(f"unexpected ')' at byte {i}")
            completed = stack.pop()
            stack[-1].append(completed)
            i += 1
        else:
            colon = data.find(b":", i)
            if colon == -1:
                raise ValueError(f"missing ':' in atom length at byte {i}")
            len_bytes = data[i:colon]
            if not CSEXP_LEN_RE.match(len_bytes):
                raise ValueError(f"invalid atom length {len_bytes!r} at byte {i}")
            length = int(len_bytes)
            start = colon + 1
            end = start + length
            if end > n:
                raise ValueError(
                    f"truncated atom at byte {i}: need {length} bytes, have {n - start}"
                )
            try:
                atom = data[start:end].decode("utf-8")
            except UnicodeDecodeError as exc:
                raise ValueError(f"invalid UTF-8 atom at byte {i}: {exc}") from exc
            stack[-1].append(atom)
            i = end

        if len(stack) == 1 and len(stack[0]) == 1 and i < n:
            raise ValueError(f"trailing bytes after top-level csexp at byte {i}")

    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError("unclosed list in csexp input")
    return stack[0][0]


def _assoc_fields(entries: object, what: str) -> dict[str, object]:
    if not isinstance(entries, list):
        raise ValueError(f"expected list for {what}")
    fields: dict[str, object] = {}
    for entry in entries:
        if not isinstance(entry, list) or len(entry) != 2 or not isinstance(entry[0], str):
            raise ValueError(f"malformed field in {what}: {entry!r}")
        fields[entry[0]] = entry[1]
    return fields


def _extract_optional_path(fields: dict[str, object], key: str, what: str) -> str | None:
    raw = fields.get(key)
    if raw is None or raw == []:
        return None
    if isinstance(raw, list) and len(raw) == 1 and isinstance(raw[0], str) and raw[0]:
        return raw[0]
    raise ValueError(f"malformed {key!r} field in {what}: {raw!r}")


def parse_workspace_libraries(data: bytes) -> dict[str, set[str]]:
    """Extract {library_name: {live_module_relpaths}} for local libraries from dune describe csexp.

    Each live module path is `<Mod>` for an unwrapped module or wrapped root, or
    `<Lib>/<Mod>` for a wrapped submodule (whose `.cmt`/`.cmti` stem is
    `<lib>__<mod>`, case-insensitive).
    """
    tree = parse_csexp(data)
    if not isinstance(tree, list):
        raise ValueError("expected top-level list from `dune describe workspace`")

    libraries: dict[str, set[str]] = {}
    for item in tree:
        if not isinstance(item, list) or len(item) != 2 or not isinstance(item[0], str):
            raise ValueError(f"malformed top-level entry in workspace description: {item!r}")
        if item[0] != "library":
            continue
        fields = _assoc_fields(item[1], "library")
        if fields.get("local") != "true":
            continue
        lib_name = fields.get("name")
        if not isinstance(lib_name, str) or not lib_name:
            raise ValueError(f"missing local library name: {fields!r}")
        if lib_name in libraries:
            raise ValueError(f"duplicate local library in workspace description: {lib_name!r}")
        raw_modules = fields.get("modules")
        if not isinstance(raw_modules, list):
            raise ValueError(f"missing modules list for library {lib_name!r}")
        wrapped_root = lib_name[0].upper() + lib_name[1:]
        lib_lower = lib_name.lower()
        mod_paths: set[str] = set()
        for mod_entry in raw_modules:
            mod_fields = _assoc_fields(mod_entry, f"module of {lib_name}")
            mod_name = mod_fields.get("name")
            if not isinstance(mod_name, str) or not mod_name:
                raise ValueError(f"missing module name in library {lib_name!r}: {mod_fields!r}")
            what = f"module {mod_name!r} of {lib_name!r}"
            cmt = _extract_optional_path(mod_fields, "cmt", what)
            cmti = _extract_optional_path(mod_fields, "cmti", what)
            artifact = cmt or cmti
            if artifact is None:
                raise ValueError(f"missing cmt/cmti path for {what}")
            stem_lower = Path(artifact).stem.lower()
            if stem_lower == f"{lib_lower}__{mod_name.lower()}":
                mod_paths.add(f"{wrapped_root}/{mod_name}")
            else:
                mod_paths.add(mod_name)
        libraries[lib_name] = mod_paths

    return libraries


def detect_dune_workspace(html_root: Path) -> tuple[Path, str] | None:
    """Return (workspace_root, context) when html_root is <ws>/_build/<ctx>/_doc/_html."""
    root = html_root.resolve()
    if root.name != "_html":
        return None
    doc_dir = root.parent
    if doc_dir.name != "_doc":
        return None
    ctx_dir = doc_dir.parent
    build_dir = ctx_dir.parent
    if build_dir.name != "_build" or not ctx_dir.name:
        return None
    ws_root = build_dir.parent
    if not (ws_root / "dune-project").is_file():
        return None
    return ws_root, ctx_dir.name


def load_workspace_libraries(
    workspace_root: Path, context: str = "default"
) -> dict[str, set[str]]:
    """Run `dune describe workspace` and return current local libraries and modules.

    Under `dune build @api-index-check`, the running Dune holds the lock on its
    build directory, so this one works in a temporary build directory.
    """
    cmd = [
        "dune",
        "describe",
        "workspace",
        "--display=quiet",
        "--root",
        str(workspace_root),
        f"--context={context}",
        "--format=csexp",
        "--lang=0.1",
    ]
    try:
        with tempfile.TemporaryDirectory(prefix="api-index-dune-") as build_dir:
            env = {**os.environ, "DUNE_BUILD_DIR": build_dir}
            proc = subprocess.run(cmd, capture_output=True, check=False, env=env)
    except OSError as exc:
        raise RuntimeError(f"could not invoke `dune`: {exc}") from exc
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"`dune describe workspace` exited with status {proc.returncode}"
            + (f": {detail}" if detail else "")
        )
    try:
        return parse_workspace_libraries(proc.stdout)
    except ValueError as exc:
        raise RuntimeError(f"could not parse `dune describe workspace` output: {exc}") from exc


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


def _is_live_library_path(
    lib_name: str,
    sub_parts: tuple[str, ...],
    workspace_libraries: dict[str, set[str]],
) -> bool:
    """Return True when sub_parts under <lib>@<hex>/ matches a live Dune module path."""
    live_paths = workspace_libraries.get(lib_name)
    if live_paths is None or not sub_parts:
        return False
    top = sub_parts[0]
    if top not in live_paths:
        return False
    wrapped_root = lib_name[0].upper() + lib_name[1:]
    if top == wrapped_root and len(sub_parts) >= 2:
        second = sub_parts[1]
        if second == "index.html" or second.startswith(NON_MODULE_CHILD_PREFIXES):
            return True
        return f"{top}/{second}" in live_paths
    return True


def _classify_library_pages(
    lib_dir: Path,
    lib_name: str,
    workspace_libraries: dict[str, set[str]] | None,
) -> tuple[list[Path], list[Path]]:
    """Partition module index.html files inside one <lib>@<hex> dir into (live, stale)."""
    live_pages: list[Path] = []
    stale_pages: list[Path] = []
    wrapped_root_name = lib_name[0].upper() + lib_name[1:]

    for child in sorted(lib_dir.iterdir(), key=lambda p: p.name):
        if not child.is_dir():
            continue
        child_index = child / "index.html"
        if not child_index.is_file():
            continue
        child_is_live = workspace_libraries is None or _is_live_library_path(
            lib_name, (child.name, "index.html"), workspace_libraries
        )
        (live_pages if child_is_live else stale_pages).append(child_index.resolve())

        if child.name == wrapped_root_name:
            for sub in sorted(child.iterdir(), key=lambda p: p.name):
                if not sub.is_dir():
                    continue
                if sub.name.startswith(NON_MODULE_CHILD_PREFIXES):
                    continue
                sub_index = sub / "index.html"
                if sub_index.is_file():
                    sub_is_live = workspace_libraries is None or _is_live_library_path(
                        lib_name,
                        (child.name, sub.name, "index.html"),
                        workspace_libraries,
                    )
                    (live_pages if sub_is_live else stale_pages).append(
                        sub_index.resolve()
                    )

    return live_pages, stale_pages


def _is_stale_target(
    target: Path,
    root: Path,
    workspace_libraries: dict[str, set[str]],
) -> bool:
    """Return True when target lies under a private library or module path absent from Dune."""
    rel_parts = target.relative_to(root).parts
    if not rel_parts:
        return False
    match = PRIVATE_LIB_DIR_RE.match(rel_parts[0])
    if not match:
        return False
    return not _is_live_library_path(match.group(1), rel_parts[1:], workspace_libraries)


def check_api_index(
    html_root: Path,
    *,
    workspace_libraries: dict[str, set[str]] | None = None,
    fail_on_stale: bool = False,
    stale_out: list[str] | None = None,
) -> tuple[list[str], int, int]:
    """Check the generated odoc HTML tree.

    Returns (errors, checked_links, required_private_pages).
    """
    errors: list[str] = []
    checked_links = 0

    if fail_on_stale and workspace_libraries is None:
        return (
            [
                "--fail-on-stale requires Dune workspace reconciliation; "
                "pass --workspace-root or run against <workspace>/_build/<context>/_doc/_html"
            ],
            0,
            0,
        )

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
    linked_stale_targets: set[Path] = set()
    for href, _ in top_page.hrefs:
        checked_links += 1
        target, err = _resolve_local_href(
            href, top_index, root, top_page.ids, allow_same_page_fragment=False
        )
        if err:
            errors.append(err)
        elif target is not None:
            if workspace_libraries is not None and _is_stale_target(
                target, root, workspace_libraries
            ):
                linked_stale_targets.add(target)
                errors.append(
                    f"index.html links to stale private library page not in the current Dune workspace: {href!r} "
                    "(run `dune clean` and rebuild `@doc-private`)"
                )
            else:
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
        elif target is not None:
            if workspace_libraries is not None and _is_stale_target(
                target, root, workspace_libraries
            ):
                linked_stale_targets.add(target)
                errors.append(
                    f"invargent/index.html links to stale private library page not in the current Dune workspace: {href!r} "
                    "(update doc/index.mld and run `dune clean` before rebuilding `@doc-private`)"
                )
            elif in_content:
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

    live_lib_dirs: list[tuple[Path, str]] = []
    live_dirs_by_lib: dict[str, list[Path]] = {}
    stale_entries: list[str] = []

    for lib_dir, lib_name in private_lib_dirs:
        if workspace_libraries is not None and lib_name not in workspace_libraries:
            _, stale_pages = _classify_library_pages(lib_dir, lib_name, workspace_libraries)
            if stale_pages:
                for page in stale_pages:
                    if page not in linked_stale_targets:
                        stale_entries.append(page.relative_to(root).as_posix())
            else:
                stale_entries.append(f"{lib_dir.name}/")
            continue
        live_lib_dirs.append((lib_dir, lib_name))
        live_dirs_by_lib.setdefault(lib_name, []).append(lib_dir)

    if not live_lib_dirs:
        errors.append(
            f"no current private-library directories (<lib>@<hex>) found under {html_root}; "
            "run `dune clean` and `dune build @doc-private`"
        )

    for lib_name, dirs in sorted(live_dirs_by_lib.items()):
        if len(dirs) > 1:
            names = ", ".join(d.name for d in dirs)
            errors.append(
                f"multiple hashed directories for private library {lib_name!r}: {names} "
                "(run `dune clean` and rebuild `@doc-private`)"
            )

    required_pages: list[Path] = []
    for lib_dir, lib_name in live_lib_dirs:
        lib_pages, stale_pages = _classify_library_pages(
            lib_dir, lib_name, workspace_libraries
        )
        for page in stale_pages:
            if page not in linked_stale_targets:
                stale_entries.append(page.relative_to(root).as_posix())
        if not lib_pages:
            errors.append(
                f"private library directory has no module index.html pages: {lib_dir.name}"
            )
            continue
        required_pages.extend(lib_pages)

    if stale_out is not None:
        stale_out.extend(stale_entries)

    if fail_on_stale:
        for rel in stale_entries:
            errors.append(
                f"stale private library entry not in the current Dune workspace: ../{rel} "
                "(run `dune clean` and rebuild `@doc-private`)"
            )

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
    ws_group = parser.add_mutually_exclusive_group()
    ws_group.add_argument(
        "--workspace-root",
        type=Path,
        default=None,
        help="Dune workspace root to query for current local libraries.",
    )
    ws_group.add_argument(
        "--no-dune",
        action="store_true",
        help="Do not query Dune; require every <lib>@<hex> page present under html_root.",
    )
    parser.add_argument(
        "--fail-on-stale",
        action="store_true",
        help="Fail if any stale private-library directory or page exists under html_root.",
    )
    args = parser.parse_args(argv)
    if args.fail_on_stale and args.no_dune:
        parser.error("--fail-on-stale cannot be combined with --no-dune")

    html_root = Path(args.html_root)
    workspace_libraries: dict[str, set[str]] | None = None
    if not args.no_dune:
        detected = detect_dune_workspace(html_root)
        if args.workspace_root is not None:
            ws_root = args.workspace_root
            ctx = detected[1] if detected is not None else "default"
            try:
                workspace_libraries = load_workspace_libraries(ws_root, context=ctx)
            except RuntimeError as exc:
                print(
                    f"ERROR: {exc}; pass --no-dune to check without Dune",
                    file=sys.stderr,
                )
                return 1
        elif detected is not None:
            ws_root, ctx = detected
            try:
                workspace_libraries = load_workspace_libraries(ws_root, context=ctx)
            except RuntimeError as exc:
                print(
                    f"ERROR: {exc}; pass --no-dune to check without Dune",
                    file=sys.stderr,
                )
                return 1

    stale_entries: list[str] = []
    errors, checked_links, required_pages = check_api_index(
        html_root,
        workspace_libraries=workspace_libraries,
        fail_on_stale=args.fail_on_stale,
        stale_out=stale_entries,
    )
    if stale_entries and not args.fail_on_stale:
        sample = ", ".join(stale_entries[:3])
        if len(stale_entries) > 3:
            sample += f", ... (+{len(stale_entries) - 3} more)"
        print(
            f"NOTE: ignored {len(stale_entries)} stale odoc entry(ies) not in the current "
            f"Dune workspace ({sample}); run `dune clean` to remove them.",
            file=sys.stderr,
        )
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        if workspace_libraries is None and any(
            "does not link to private library page" in err for err in errors
        ):
            print(
                "HINT: if an unlinked page is left over from a library move or deletion, "
                "run `dune clean` before `dune build @doc-private`.",
                file=sys.stderr,
            )
        return 1

    print(
        f"OK: verified {checked_links} links and {required_pages} private library pages "
        f"under {args.html_root}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
