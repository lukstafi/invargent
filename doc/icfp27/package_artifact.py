#!/usr/bin/env python3
"""Build the anonymous review archive from two trusted Git commits.

Read only the paths below at HEAD and at the full commit ID in the leading
results.csv header. Package the Lean modules that the ICFP text at HEAD cites,
as read by lean/check_paper_declarations.py, and their imports. Its header
states which citations it reads, and Lean CI refuses one in any other section.
A citation inside a TeX comment counts. If the first word on a Lean line is
'import', require one module from the set Std, DatatypeInvariants and
InvarGenT.*. This reads physical lines without interpreting Lean comments or
modifiers.
Scan every final member name and UTF-8 body for the author's names and
handle, personal home paths and literal
web URLs outside the upstream list. Reject binary data. This checks plain
text, not obfuscation, indirect identification by tool name or commit ID,
or the contents of linked sites. The packager itself stays outside the zip.

In the replay's leading comment lines, require exactly one literal
'# results_sha256:' field with one space and the published results digest.
Ignore the CSV body when checking this link. In cross_host.json, require
table_sha256 to match the four published CSVs before redaction and rewrite
those four digests after redaction. Require the fault patches, after redaction,
to be exactly those of the catalogue published with the fault counts, by name
and SHA-256.

Use a stable, ordinary output directory and private temporary storage. Write
the zip in a temporary directory inside the output directory, then hard-link it
to artifact.zip, which must be absent. Refuse existing files, directories,
links (including dangling links), FIFOs, devices and every other existing kind,
and leave them untouched. A failed or interrupted write leaves no artifact.zip.
A killed process can leave the temporary directory behind. Descriptor paths and
filesystems without hard links are unsupported.
"""

import argparse
import hashlib
import io
from itertools import takewhile
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

if __package__:
    from . import gen_numbers
else:
    import gen_numbers

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lean"))
import check_paper_declarations as lean_citations
sys.path.insert(0, str(ROOT / "bench"))
import search_faults

PAPER = "doc/icfp27"
# Every ICFP source whose Lean citations CI checks. paper.tex only defines the macros.
CITING = tuple(path.relative_to(ROOT).as_posix() for path in lean_citations.PAPERS
               if path.parent == ROOT / PAPER and path != lean_citations.ICFP_PAPER)
RESULTS = "bench/results/results.csv"
RETRIES = "bench/results/invariant_retries.csv"
ABLATION = "bench/results/ablation.csv"
SF_BASELINE = "bench/results/search_faults/baseline.csv"
SF_ABLATION = "bench/results/search_faults/ablation_other_type.csv"
SF_RESULTS = "bench/results/search_faults/results.csv"
SF_ANNOTATED = "bench/results/search_faults/annotated.csv"
SF_MEASURED_CATALOGUE = "bench/results/search_faults/manifest.tsv"
SF_CATALOGUE = "bench/search_faults/manifest.tsv"
CROSS_HOST = "bench/results/cross_host.json"
CROSS_HOST_TABLES = ("results.csv", "entry_any.csv", "floor_division.csv", "ablation.csv")
MEASURED = (
    "LICENSE", "dune", "dune-project", "src", "examples/*.gadt",
    "examples/*.gadti.target", "bench/programs.tsv", "bench/floor/*.gadt",
)
AUTO_SETTINGS = "bench/auto_settings.tsv"
PUBLISHED = (
    "bench/dsolve.tsv", "bench/liquidhaskell.tsv", "bench/liquid",
    "bench/setup.sh", "bench/evaluate.py", "bench/checker_solvers.py",
    "tools/diff_check_logs.py", "bench/floor_division.py", "bench/mutation_study.py",
    "bench/search_faults.py", SF_CATALOGUE, "bench/search_faults/*.patch",
    "bench/pre_witness.py", "bench/invariant_replay.py",
    "bench/quantified_queries.py", "bench/results/quantified_queries.csv",
    "bench/witness_queries.py", "bench/results/witness_queries.csv",
    "bench/default_search.py", "bench/results/default_search.csv",
    "bench/query_times.py", "bench/results/query_times.csv",
    "bench/strategy_runs.py", "bench/results/strategies_checked.csv",
    "bench/results/strategy_limits.csv",
    "bench/compare.py", "bench/parity_tally.py", "bench/results/linux/*.csv",
    RESULTS, RETRIES, "bench/results/toolchain.txt",
    "bench/results/entry_any.csv", "bench/results/ablation.csv",
    "bench/results/checker_solvers.csv", "bench/results/floor_division.csv",
    "bench/results/pre_witness.csv", "bench/results/round_trip.csv", CROSS_HOST, "bench/results/mutation/*.csv",
    "bench/results/search_faults/*.csv", SF_MEASURED_CATALOGUE,
    f"{PAPER}/gen_numbers.py", f"{PAPER}/numbers.tex", f"{PAPER}/tables.tex",
    f"{PAPER}/count_checker.ml", f"{PAPER}/checker-lines.tex", f"{PAPER}/artifact.md",
    f"{PAPER}/artifact-lakefile.toml", "lean/lean-toolchain",
    "lean/DatatypeInvariants.lean", "lean/InvarGenT/*.lean",
)


def snapshot(commit, paths):
    raw = subprocess.check_output(
        ["git", "archive", "--format=tar", commit + "^{commit}", *paths], cwd=ROOT)
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for member in archive:
            if member.isdir():
                continue
            if not member.isfile():
                raise ValueError(f"not a regular Git file: {member.name}")
            files[member.name] = archive.extractfile(member).read()
    return files


def cited_modules(papers):
    """Name the Lean modules cited in the ICFP sources, given as path and bytes."""
    return sorted({module for path, data in papers.items()
                   for citation in lean_citations.PAPERS[ROOT / path](data.decode("utf-8"))
                   for module in citation.modules})


def select_proofs(files, modules):
    sources = {p: files.pop(p) for p in list(files) if p.endswith(".lean")}
    pending = list(modules)
    files["proofs/InvarGenT.lean"] = "".join(f"import {m}\n" for m in pending).encode()
    files["proofs/lean-toolchain"] = files.pop("lean/lean-toolchain")
    files["proofs/lakefile.toml"] = files.pop(f"{PAPER}/artifact-lakefile.toml")
    while pending:
        name = pending.pop().replace(".", "/") + ".lean"
        dest = "proofs/" + name
        if dest in files:
            continue
        files[dest] = sources["lean/" + name]
        for line in files[dest].decode().splitlines():
            words = line.split()
            if words[:1] != ["import"] or words == ["import", "Std"]:
                continue
            # Some modules under InvarGenT import thesis files outside the archive.
            if len(words) != 2 or not re.fullmatch(r"InvarGenT(?:\.\w+)+|DatatypeInvariants",
                                                   words[1]):
                raise ValueError(f"unsupported Lean import in {name}: {line}")
            pending.append(words[1])


def redact(path, data):
    if path == "dune-project":
        data = data.replace(b'(source\n (github lukstafi/invargent))\n\n', b'')
        return data.replace(b'(authors "Lukasz Stafiniak")', b'(authors "Anonymous")')
    if path == "src/dune":
        # NativeOracle copies a thesis driver. Later stanzas only drive tests.
        before, marker, _ = data.partition(b"(rule\n (target NativeOracle.ml)")
        if not marker:
            raise ValueError("review the NativeOracle dependency in src/dune")
        return before.rstrip() + b"\n"
    if path.startswith("src/"):
        data = data.replace(b"@author Lukasz Stafiniak lukstafi (AT) gmail.com",
                            b"@author Anonymous")
        return data.replace(b"(C) Lukasz Stafiniak ", b"(C) Anonymous ")
    if path.endswith((".gadt", ".hs")):
        # Keep byte offsets in the published mutation plan.
        return data.replace(b"Translated to InvarGenT: Lukasz Stafiniak,",
                            b"Translated to InvarGenT: Anonymous       ,").replace(
                                b"(* lukstafi:", b"(* reviewer:")
    if path.startswith("bench/results/"):
        return (
            data.replace(b"box: Lukaszs-MacBook-Pro", b"box: macbook-pro")
            .replace(b"(box Lukaszs-MacBook-Pro)", b"(box macbook-pro)")
            .replace(b"box: LukaszsacStudio.fritz.box", b"box: mac-studio")
        )
    return data


IDENTITY = re.compile(r"stafiniak|lukstafi|[lł]ukasz|[/\\](?:users|home)[/\\]", re.I)
WEB = re.compile(r"https?://", re.I)
UPSTREAM = re.compile(
    r"https://(?:(?:fsf\.org|www\.gnu\.org|www\.haskell\.org|ranjitjhala\.github\.io)/"
    r"|github\.com/(?:Z3Prover|uuverifiers|usi-verification-and-security|ucsd-progsys)/)")


def check_text(path, data):
    for text in (path, data.decode("utf-8")):
        if ("\0" in text or IDENTITY.search(text)
                or any(not UPSTREAM.match(text, url.start()) for url in WEB.finditer(text))):
            raise ValueError(f"anonymity check failed: {path}")


def add_compiler(root, files):
    results = root / RESULTS
    results.parent.mkdir(parents=True)
    results.write_bytes(files[RESULTS])
    header, _, rows = gen_numbers.read_csv_table(results, RESULTS)
    revision = gen_numbers.parse_header_meta(header, {"invargent"}, RESULTS).get("invargent", "")
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("results.csv must name a full, clean compiler commit")
    toolchain = "bench/results/toolchain.txt"
    metadata = gen_numbers.parse_header_meta(files[toolchain].decode().splitlines(),
                                             {"invargent"}, toolchain)
    if metadata.get("invargent") != revision:
        raise ValueError("toolchain.txt disagrees with results.csv")
    # Runs before the manifest had -auto rows have no table of their settings.
    auto = any("-auto" in row["flags"].split() for row in rows)
    files.update(snapshot(revision, MEASURED + (AUTO_SETTINGS,) if auto else MEASURED))
    for row in rows:
        name = row["program"]
        fixture = files[f"examples/{name}.gadt"]
        if hashlib.sha256(fixture).hexdigest() != row["fixture_sha256"]:
            raise ValueError(f"measured fixture mismatch: {name}")
        # Some rejections have no target. Two programs use an annotated
        # neighbour's signature, as recorded by evaluate.py.
        target = row["reference_target"]
        if row["expected_type"] in ("yes", "no") and not target:
            raise ValueError(f"missing reference target: {name}")
        if target:
            signature = files[f"examples/{target}"]
            if hashlib.sha256(signature).hexdigest() != row["reference_sha256"]:
                raise ValueError(f"reference signature mismatch: {name}")
    print(f"compiler {revision}, {len(rows)} programs")


def check_fault_patches(root, files):
    """Require the patches written to `root` to be exactly those behind the fault counts."""
    if files[SF_CATALOGUE] != files[SF_MEASURED_CATALOGUE]:
        raise ValueError(f"{SF_CATALOGUE} has changed since the search-fault study was published")
    catalogue = root / SF_CATALOGUE
    # This compares each patch with its digest, but only the patches the catalogue names.
    _, entries = search_faults.load_manifest(catalogue, catalogue.parent)
    named = {entry["patch_path"].relative_to(root).as_posix() for entry in entries}
    extra = {path for path in files if path.endswith(".patch")} - named
    if extra:
        raise ValueError(f"patches missing from {SF_CATALOGUE}: {', '.join(sorted(extra))}")


def _rebind_digest(files, target_path, source_path, field, orig_digest):
    """Preserve a `# <field>: <sha256>` link across redaction when it already matched."""
    if target_path not in files or source_path not in files:
        return
    updated = hashlib.sha256(files[source_path]).hexdigest()
    prefix = f"# {field}:".encode()
    link = f"# {field}: {orig_digest}".encode()
    header = takewhile(lambda line: line.startswith(b"#"), files[target_path].splitlines())
    links = [line for line in header if line.startswith(prefix)]
    if links != [link]:
        message = f"{target_path} does not identify {source_path}"
        if len(links) == 1 and re.fullmatch(rb"# [a-z0-9_]+: [0-9a-f]{64}", links[0]):
            recorded = links[0].split()[2].decode("ascii")
            message += f" ({field} recorded {recorded}, actual {orig_digest})"
        raise ValueError(message)
    files[target_path] = files[target_path].replace(link, f"# {field}: {updated}".encode(), 1)


def anonymize(files):
    # gen_numbers omits retry counts on a stale digest and refuses a stale
    # cross-host summary. Preserve both links only when the published files
    # already identified these exact results.
    original = hashlib.sha256(files[RESULTS]).hexdigest()
    ab_orig = hashlib.sha256(files[ABLATION]).hexdigest() if ABLATION in files else None
    sf_base_orig = hashlib.sha256(files[SF_BASELINE]).hexdigest() if SF_BASELINE in files else None
    sf_res_orig = hashlib.sha256(files[SF_RESULTS]).hexdigest() if SF_RESULTS in files else None
    original_tables = {
        name: hashlib.sha256(files[f"bench/results/{name}"]).hexdigest()
        for name in CROSS_HOST_TABLES
    }
    files = {p: redact(p, data) for p, data in files.items()}
    updated = hashlib.sha256(files[RESULTS]).hexdigest()
    updated_tables = {
        name: hashlib.sha256(files[f"bench/results/{name}"]).hexdigest()
        for name in CROSS_HOST_TABLES
    }
    link = f"# results_sha256: {original}".encode()
    header = takewhile(lambda line: line.startswith(b"#"), files[RETRIES].splitlines())
    links = [line for line in header if line.startswith(b"# results_sha256:")]
    if links != [link]:
        message = "invariant_retries.csv does not identify the published results"
        if len(links) == 1 and re.fullmatch(rb"# results_sha256: [0-9a-f]{64}", links[0]):
            recorded = links[0].split()[2].decode("ascii")
            message += f" (results.csv SHA-256 recorded {recorded}, actual {original})"
        raise ValueError(message)
    files[RETRIES] = files[RETRIES].replace(link, f"# results_sha256: {updated}".encode(), 1)
    if ab_orig is not None:
        _rebind_digest(files, SF_ABLATION, ABLATION, "ablation_sha256", ab_orig)
    if sf_base_orig is not None:
        _rebind_digest(files, SF_RESULTS, SF_BASELINE, "baseline_sha256", sf_base_orig)
    if sf_res_orig is not None:
        _rebind_digest(files, SF_ANNOTATED, SF_RESULTS, "results_sha256", sf_res_orig)
    summary = gen_numbers.parse_strict_json(files[CROSS_HOST].decode("utf-8"), CROSS_HOST)
    if not isinstance(summary, dict) or summary.get("table_sha256") != original_tables:
        raise ValueError("cross_host.json does not identify the published tables")
    summary["table_sha256"] = updated_tables
    files[CROSS_HOST] = (json.dumps(summary, indent=2, allow_nan=False) + "\n").encode("utf-8")
    for path, data in files.items():
        check_text(path, data)
    return files


def verify(root, files):
    for path, data in files.items():
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    check_fault_patches(root, files)
    count = subprocess.check_output(["ocaml", f"{PAPER}/count_checker.ml", "."], cwd=root)
    if count != files[f"{PAPER}/checker-lines.tex"]:
        raise ValueError("checker-lines.tex differs from the packaged checker size")
    subprocess.run([sys.executable, "-B", f"{PAPER}/gen_numbers.py", "--out", "."],
                   cwd=root, check=True)
    for name in ("numbers.tex", "tables.tex"):
        if (root / name).read_bytes() != files[f"{PAPER}/{name}"]:
            raise ValueError(f"{name} differs on replay of anonymized tables")


def write_archive(output, files):
    """Publish a complete zip at the absent path `output`, or leave that path alone."""
    # mkdtemp shortens link/.. textually, which can name another directory.
    with tempfile.TemporaryDirectory(prefix=".artifact-", dir=output.parent.resolve()) as tmp:
        partial = Path(tmp) / output.name
        with zipfile.ZipFile(partial, "x") as archive:
            for path, data in sorted(files.items()):
                info = zipfile.ZipInfo(path)
                info.external_attr = (0o100755 if path == "bench/setup.sh" else 0o100644) << 16
                archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
        # Unlike a rename, a link refuses every existing destination.
        os.link(partial, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    publication = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT).strip().decode()
    print(f"publication {publication}")
    files = snapshot(publication, PUBLISHED)
    files["README.md"] = files.pop(f"{PAPER}/artifact.md")
    select_proofs(files, cited_modules(snapshot(publication, CITING)))
    with tempfile.TemporaryDirectory() as tmp:
        add_compiler(Path(tmp), files)
        files = anonymize(files)
        verify(Path(tmp), files)
    output = args.directory / "artifact.zip"
    write_archive(output, files)
    print(output)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"package_artifact: {error}")
