"""Check that copyable constructor arrows survive LuaLaTeX PDF rendering.

Boundary:
- Reads only `pdftotext <pdf> -` output (with whitespace collapsed to single
  spaces), restricted to the toplevel syntax-summary table bounded by the
  surrounding prose anchors ("Toplevel expressions (corresponding to structure
  items in OCaml)" through "Toplevel non-recursive let definitions are
  polymorphic as an exception.").
- Checks the three `Cons` constructor declaration examples in that table:
  - `datacons Cons : all n a. a * List(a,n) --> List(a,n+1)`
  - `datacons Cons : ∀n,a. a * List(a,n) ⟶ List(a,n+1)`
  - `type List += Cons : all n a. a * List(a,n) --> List(a,n+1)`
- Leaves all other PDF text, layout, and arrows outside that table unchecked.
- `--negative-control <manual.tex>` copies the manual source to a temporary
  directory, restores `$\\longrightarrow$` in the Unicode `datacons Cons` row
  (requiring exactly one substitution), rebuilds the PDF with LuaLaTeX, and
  verifies that the check rejects the degraded `−→` output.
"""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


TABLE_START_ANCHOR = "Toplevel expressions (corresponding to structure items in OCaml)"
TABLE_END_ANCHOR = "Toplevel non-recursive let definitions are polymorphic as an exception."

EXPECTED_CONSTRUCTOR_PATTERNS = (
    (
        "ASCII datacons Cons arrow (-->)",
        re.compile(r"datacons Cons : all n a\. a \* List\(a,n\) --> List\(a,n\+1\)"),
    ),
    (
        "Unicode datacons Cons arrow (⟶)",
        re.compile(r"datacons Cons : ∀\s*n,a\. a \* List\(a,n\) ⟶ List\(a,n\+1\)"),
    ),
    (
        "ASCII extensible type += Cons arrow (-->)",
        re.compile(r"type List \+= Cons : all n a\. a \* List\(a,n\) --> List\(a,n\+1\)"),
    ),
)

DEGRADED_ARROW_PATTERN = re.compile(
    r"datacons Cons : ∀\s*n,a\. a \* List\(a,n\) \u2212\s*\u2192 List\(a,n\+1\)"
)

SOURCE_UNICODE_ARROW = r"datacons Cons : $\forall$n,a. a * List(a,n) ⟶"
SOURCE_RAW_LATEX_ARROW = r"datacons Cons : $\forall$n,a. a * List(a,n) $\longrightarrow$"


def extract_pdf_text(pdf_path):
    if shutil.which("pdftotext") is None:
        raise SystemExit("check_manual_arrows.py requires pdftotext on PATH.")
    proc = subprocess.run(
        ["pdftotext", str(pdf_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    return " ".join(proc.stdout.split())


def extract_syntax_table(normalized_text):
    if normalized_text.count(TABLE_START_ANCHOR) != 1:
        raise SystemExit(
            f"Expected 1 occurrence of syntax-table start anchor {TABLE_START_ANCHOR!r}."
        )
    if normalized_text.count(TABLE_END_ANCHOR) != 1:
        raise SystemExit(
            f"Expected 1 occurrence of syntax-table end anchor {TABLE_END_ANCHOR!r}."
        )
    start = normalized_text.index(TABLE_START_ANCHOR) + len(TABLE_START_ANCHOR)
    end = normalized_text.index(TABLE_END_ANCHOR)
    if end <= start:
        raise SystemExit("Syntax-table end anchor precedes start anchor.")
    return normalized_text[start:end]


def missing_arrows(normalized_text):
    table_text = extract_syntax_table(normalized_text)
    return [
        label
        for label, pattern in EXPECTED_CONSTRUCTOR_PATTERNS
        if pattern.search(table_text) is None
    ]


def check_pdf(pdf_path):
    text = extract_pdf_text(pdf_path)
    missing = missing_arrows(text)
    if missing:
        raise SystemExit(
            f"{pdf_path}: missing copyable constructor arrow(s): {', '.join(missing)}"
        )
    print(f"Verified all {len(EXPECTED_CONSTRUCTOR_PATTERNS)} constructor arrows in {pdf_path}.")


def run_negative_control(manual_tex):
    if shutil.which("latexmk") is None:
        raise SystemExit("check_manual_arrows.py --negative-control requires latexmk on PATH.")
    source = Path(manual_tex).read_text(encoding="utf-8")
    count = source.count(SOURCE_UNICODE_ARROW)
    if count != 1:
        raise SystemExit(
            f"{manual_tex}: expected 1 occurrence of {SOURCE_UNICODE_ARROW!r}, found {count}"
        )
    mutated = source.replace(SOURCE_UNICODE_ARROW, SOURCE_RAW_LATEX_ARROW, 1)
    with tempfile.TemporaryDirectory(prefix="invargent-manual-arrow-nc-") as tmp:
        tmp_dir = Path(tmp)
        tex_copy = tmp_dir / "invargent-manual.tex"
        tex_copy.write_text(mutated, encoding="utf-8")
        subprocess.run(
            [
                "latexmk",
                "-lualatex",
                "-interaction=nonstopmode",
                "-halt-on-error",
                f"-outdir={tmp_dir}",
                f"-auxdir={tmp_dir}",
                str(tex_copy),
            ],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            check=True,
        )
        text = extract_pdf_text(tmp_dir / "invargent-manual.pdf")
    table_text = extract_syntax_table(text)
    missing = missing_arrows(text)
    if missing != ["Unicode datacons Cons arrow (⟶)"]:
        raise SystemExit(
            "Negative control did not fail on the Unicode datacons Cons arrow alone: "
            f"missing={missing!r}"
        )
    if DEGRADED_ARROW_PATTERN.search(table_text) is None:
        raise SystemExit(
            "Negative control rejected ⟶, but pdftotext output did not show the degraded −→ arrow."
        )
    print("Negative control passed: raw $\\longrightarrow$ rendered as −→ and was rejected.")


def main(argv):
    if len(argv) == 2 and argv[1] != "--negative-control":
        check_pdf(Path(argv[1]))
    elif len(argv) == 3 and argv[1] == "--negative-control":
        run_negative_control(Path(argv[2]))
    else:
        raise SystemExit(
            "Usage: check_manual_arrows.py <invargent-manual.pdf> | "
            "--negative-control <invargent-manual.tex>"
        )


if __name__ == "__main__":
    main(sys.argv)
