r"""Check the manual's CLI transcripts, numeric option defaults and binary search.

Read literal code blocks that start with a "$ " prompt. Recognize two setup
lines and the invargent command allowlist below. The setup is supplied by Dune.
Compare output with normalized whitespace and standalone [...] lines for
omitted text between whole tokens.

Read numeric (default N) markers in the CLI section's description list.
Each marker needs a literal \tmverbatim option label and a matching numeric
default on that option's -help line. Prose outside the list, qualitative
defaults, other TeX forms and other code samples are outside the check.
For binary search, require one code block containing the bsearch definition
and one starting with "val bsearch :". Compare the full displayed signature
with -inform for both the displayed program and its annotated variant,
allowing whitespace changes but no omissions. The prose is outside the check.
"""

from decimal import Decimal
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile


SETUP = [
    ("dune build @install", ""),
    ('export PATH="$PWD/_build/install/default/bin:$PATH"', ""),
]
TRANSCRIPT_STATUSES = {
    ("examples/binary_upper_bound.gadt",): 0,
    ("-inform", "examples/avl_tree.gadt"): 0,
    ("-inform", "examples/flatten_septs.gadt"): 2,
    ("-inform", "-term_abduction_timeout", "3000", "examples/flatten_septs.gadt"): 2,
    (
        "-inform", "-term_abduction_timeout", "3000",
        "-num_abduction_rotations", "4", "examples/flatten_septs.gadt",
    ): 0,
    ("-inform", "examples/non_pointwise_leq.gadt"): 2,
    ("-inform", "-prefer_guess", "examples/non_pointwise_leq.gadt"): 0,
    ("-inform", "examples/liquid_simplex_step_3a.gadt"): 2,
    (
        "-inform", "-prefer_bound_to_local", "-only_off_by_1",
        "examples/liquid_simplex_step_3a.gadt",
    ): 0,
    ("-inform", "examples/pointwise_zip2_harder.gadt"): 2,
    ("-inform", "-no_ml", "examples/pointwise_zip2_harder.gadt"): 2,
}
NUMERIC_DEFAULT = re.compile(r"\(default\s+([+-]?\d+(?:\.\d+)?)(?=\s*[,)])")


def run(args, cwd):
    return subprocess.run(
        ["timeout", "-k", "5", "600", *args], cwd=cwd, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def require_run(args, cwd, expected_status, matches, expected_output, *, location=None):
    result = run(args, cwd)
    command = shlex.join(str(arg) for arg in args)
    prefix = f"{location}: " if location else ""
    if result.returncode in (124, 137):
        raise SystemExit(f"{prefix}{command} did not finish in 600 s (exit {result.returncode}).")
    if result.returncode != expected_status or not matches(result.stdout):
        raise SystemExit(
            f"{prefix}{command} exited {result.returncode} "
            f"(expected {expected_status}).\n"
            f"Expected output: {expected_output}\nActual output:\n{result.stdout}"
        )
    return result.stdout


def check_defaults(manual, invargent):
    cli = manual.partition("\\section{Solver Parameters and CLI}\n")[2]
    cli = cli.partition("\n\\section{")[0]
    descriptions = re.findall(r"\\begin\{description\}(.*?)\\end\{description\}", cli, re.S)
    if len(descriptions) != 1:
        raise SystemExit("Expected one description list in Solver Parameters and CLI.")

    help_text = require_run([invargent, "-help"], None, 0, bool, "CLI help")
    help_options = dict(re.findall(r"(?m)^  (-[\w-]+)[ \t]+(.+)$", help_text))
    count = 0
    mismatches = []
    for item in re.split(r"(?m)^[ \t]*\\item\b", descriptions[0]):
        defaults = NUMERIC_DEFAULT.findall(item)
        if not defaults:
            continue
        label = re.match(r"\s*\[\\tmverbatim\{(-(?:[a-zA-Z0-9-]|\\_)+)\}\]", item)
        if label is None:
            raise SystemExit(f"Numeric default without a literal option label: {item.strip()}")
        option = label[1].replace(r"\_", "_")
        reported = NUMERIC_DEFAULT.findall(help_options.get(option, ""))
        if len(reported) != 1:
            mismatches.append(f"{option}: expected one numeric default in invargent -help")
        else:
            for default in defaults:
                if Decimal(default) != Decimal(reported[0]):
                    mismatches.append(
                        f"{option}: manual default {default}, invargent -help default {reported[0]}"
                    )
        count += len(defaults)
    if not count:
        raise SystemExit("Found no numeric defaults in the CLI option list.")
    if mismatches:
        raise SystemExit("\n".join(mismatches))
    print(f"Matched {count} numeric defaults against invargent -help.", flush=True)


def extract_code_blocks(manual):
    return [
        (manual.count("\n", 0, match.start(1)) + 1, match.group(1))
        for match in re.finditer(r"(?ms)^\\begin\{code\}\n(.*?)^\\end\{code\}", manual)
    ]


def decode_transcripts(blocks):
    for block_line, block in blocks:
        if not block.startswith("$ "):
            continue
        matches = list(re.finditer(r"(?m)^\$ ", block))
        for i, match in enumerate(matches):
            end = matches[i + 1].start() if i + 1 < len(matches) else len(block)
            entry_line = block_line + block.count("\n", 0, match.start())
            entry = block[match.end():end]
            command, _, output = entry.partition("\n")
            while command.endswith("\\") and output:
                continuation, _, output = output.partition("\n")
                command = command[:-1] + " " + continuation
            yield entry_line, command, output.strip()


def check_excerpt(expected, actual):
    chunks = [
        " ".join(chunk.split())
        for chunk in re.split(r"(?m)^[ \t]*\[\.\.\.\][ \t]*$", expected)
    ]
    pattern = ".*".join(r"(?<!\S)" + re.escape(chunk) + r"(?!\S)" if chunk else ""
                        for chunk in chunks)
    return any(chunks) and re.fullmatch(pattern, " ".join(actual.split())) is not None


def check_transcripts(blocks, invargent, examples, scratch, *, source_name="manual"):
    commands = list(decode_transcripts(blocks))
    for i, expected_setup in enumerate(SETUP):
        if i >= len(commands):
            raise SystemExit(
                f"{source_name}: Missing documented setup transcript: {expected_setup[0]}"
            )
        line, cmd, out = commands[i]
        if (cmd, out) != expected_setup:
            raise SystemExit(
                f"{source_name}:{line}: Expected documented setup transcript "
                f"{expected_setup[0]!r} with empty output, got {cmd!r}."
            )
    pending = TRANSCRIPT_STATUSES.copy()
    for index, (line, command, expected) in enumerate(commands[len(SETUP):]):
        location = f"{source_name}:{line}"
        try:
            tokens = shlex.split(command)
        except ValueError as err:
            raise SystemExit(
                f"{location}: Malformed transcript command ({err}): {command}"
            ) from None
        if not tokens:
            raise SystemExit(f"{location}: Empty transcript command.")
        program, *args = tokens
        key = tuple(args)
        if program != "invargent" or key not in pending or not expected:
            raise SystemExit(
                f"{location}: Unrecognized, repeated or missing-output transcript: {command}"
            )
        fixture = Path(args[-1])
        cwd = scratch / f"transcript-{index}"
        (cwd / fixture.parent).mkdir(parents=True)
        shutil.copyfile(examples / fixture.name, cwd / fixture)
        require_run(
            [invargent, *args], cwd, pending.pop(key),
            lambda output: check_excerpt(expected, output), expected,
            location=location,
        )
    if pending:
        missing = "\n".join(shlex.join(args) for args in pending)
        raise SystemExit(f"{source_name}: Missing invargent transcripts:\n{missing}")
    print(f"Matched {len(TRANSCRIPT_STATUSES)} CLI transcripts.", flush=True)


def check_bsearch(blocks, invargent, examples, cwd, *, source_name="manual"):
    programs = [block for _, block in blocks if re.search(r"(?m)^let bsearch key vec =", block)]
    if len(programs) != 1:
        raise SystemExit("Expected one displayed binary search program.")
    program = programs[0]
    comparator = re.search(r'^external let compare :[^\n]+\n  "([^"]+)"', program, re.M)
    if comparator is None:
        raise SystemExit("Missing the displayed binary search comparator.")
    (cwd / "compare.ml").write_text(
        "type lin_order = LE | GT | EQ\n"
        f"let compare = {comparator[1]}\n"
        "let () = assert (compare 1 2 = LE && compare 2 1 = GT && compare 2 2 = EQ)\n",
        encoding="utf-8",
    )
    require_run(["ocaml", "compare.ml"], cwd, 0, lambda _: True, "comparator assertions")

    signatures = [(line, block) for line, block in blocks if block.startswith("val bsearch :")]
    if len(signatures) != 1 or "[...]" in signatures[0][1]:
        raise SystemExit("Expected one complete displayed binary search signature.")
    line, signature = signatures[0]
    displayed = Path("bsearch.gadt")
    annotated = Path("liquid_bsearch2_harder4_annotated_inplace.gadt")
    (cwd / displayed).write_text(program, encoding="utf-8")
    shutil.copyfile(examples / annotated, cwd / annotated)
    for source in (displayed, annotated):
        interface = source.with_suffix(".gadti")
        expected = f"[...]\n{signature}\nInvarGenT: Generated file {interface}\n[...]"
        require_run(
            [invargent, "-inform", source], cwd, 0,
            lambda output: check_excerpt(expected, output), expected,
            location=f"{source_name}:{line}",
        )
    print("Matched both binary search signatures and checked the comparator.", flush=True)


def main():
    if shutil.which("timeout") is None:
        raise SystemExit("The manual check requires timeout with -k support on PATH.")
    manual_path, invargent = (Path(arg).absolute() for arg in sys.argv[1:])
    manual = manual_path.read_text(encoding="utf-8")
    examples = manual_path.parent.parent / "examples"
    check_defaults(manual, invargent)
    blocks = extract_code_blocks(manual)
    with tempfile.TemporaryDirectory(prefix="invargent-manual-") as directory:
        scratch = Path(directory)
        check_transcripts(blocks, invargent, examples, scratch, source_name=manual_path.name)
        bsearch = scratch / "bsearch"
        bsearch.mkdir()
        check_bsearch(blocks, invargent, examples, bsearch, source_name=manual_path.name)


if __name__ == "__main__":
    main()
