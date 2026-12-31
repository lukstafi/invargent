#!/usr/bin/env python3
"""Seed faults into the search, check every proposal, and run accepted exports.

Read only the trusted manifest (`bench/programs.tsv`), the settings that
replace `-auto` in it (`bench/auto_settings.tsv`), its `.gadt` fixtures,
`bench/results/ablation.csv` or the table given as `--ablation-csv`,
`bench/search_faults/manifest.tsv`, the unified
patches it names, and previously written CSVs of this study. Patch purity
reads only unified-diff `--- ` and `+++ ` headers; every patch must target
search or inference files under `src/` and must never touch `src/Checker.ml`,
`src/Smt.ml`, or `src/SmtDecls.ml`.

Each patched compiler is built from `git archive` inside a fresh temporary
directory and never modifies the checkout. Each compiler invocation runs in its
own fresh temporary directory with fixed filenames (`case.gadt`, `proposal.gadti`,
`proposal.ml`, `case.gadti`, `case.ml`). Output goes to stdout or to an absent
path opened exclusively (`open(..., "xb")`); existing regular files, symlinks,
directories, FIFOs, devices, and descriptor paths are refused. Discard partial
output on any non-zero exit.

Checker verdicts, `-time` summaries, and OCaml execution reuse `evaluate.py`
and `mutation_study.py`. `FaultProbe.exe` runs inference with checking disabled
so `Proposer` cannot backtrack past an unsound candidate, records the unchecked
proposal's `.gadti` and `.ml` with `OCaml.drop_assert_false := false` applied
after inference, and invokes `Checker.check_program` directly on that in-memory
annotation. For every changed proposal, the patched `Main.exe` also runs with
checking enabled to observe `Proposer` fallback recovery separately.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from hashlib import sha256
import io
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile

import evaluate as ev
import mutation_study as ms


ROOT = Path(ev.ROOT)
FAULT_DIR = ROOT / "bench/search_faults"
MANIFEST = FAULT_DIR / "manifest.tsv"
RESULTS_DIR = ROOT / "bench/results/search_faults"
ABLATION_CSV = ROOT / "bench/results/ablation.csv"

PROBE_EXE = ROOT / "_build/default/src/FaultProbe.exe"
MAIN_EXE = ROOT / "_build/default/src/Main.exe"

CHECKER_FILES = frozenset({"src/Checker.ml", "src/Smt.ml", "src/SmtDecls.ml"})
LIMITS_LINE = "inference 180 s, checker 60000 ms, compile/link/run 30 s each"

BASELINE_FIELDS = (
    "program", "tier", "flags", "fixture_sha256",
    "off_verdict", "off_sig_sha256", "off_ml_sha256",
    "on_verdict", "detail",
)

ABLATION_FIELDS = (
    "program", "tier", "strategy", "flags", "fixture_sha256",
    "default_sig_sha256", "off_verdict", "off_sig_sha256", "off_ml_sha256",
    "sig_differs", "on_verdict", "cli_verdict",
    "compile", "link", "runtime", "detail",
)

RESULT_FIELDS = (
    "fault", "program",
    "off_verdict", "off_sig_sha256", "off_ml_sha256",
    "diff_kind", "answer_differs",
    "on_verdict", "cli_verdict",
    "compile", "link", "runtime", "detail",
)

ANNOTATED_FIELDS = (
    "fault", "program",
    "on_verdict", "compile", "link", "runtime", "detail",
)


def write_output(text, out_path):
    """Write UTF-8 text to stdout or exclusively to an absent file."""
    if out_path is None:
        sys.stdout.write(text)
        sys.stdout.flush()
        return
    path = Path(out_path)
    if path.is_symlink() or path.exists():
        raise ValueError(f"output path already exists: {path}")
    with open(path, "xb") as f:
        f.write(text.encode("utf-8"))


def normalize_sig_digest(text):
    return ev.signature_sha256(ev.normalize(text))


def bytes_digest(data):
    return sha256(data).hexdigest()


def parse_patch_targets(patch_text, label):
    """Return canonical target paths modified by a unified diff, failing closed on checker files."""
    targets = []
    for line in patch_text.splitlines():
        if line.startswith("--- ") or line.startswith("+++ "):
            raw = line[4:].split("\t", 1)[0].strip()
            if raw == "/dev/null":
                continue
            if raw.startswith("a/") or raw.startswith("b/"):
                raw = raw[2:]
            norm = posixpath.normpath(raw)
            if (not raw or raw.startswith("/") or "\\" in raw
                    or norm != raw or ".." in norm.split("/")):
                raise ValueError(f"{label}: non-canonical patch target {raw!r}")
            targets.append(norm)
    unique = sorted(set(targets))
    if not unique:
        raise ValueError(f"{label}: patch modifies no files")
    for path in unique:
        if path in CHECKER_FILES:
            raise ValueError(f"{label}: patch touches forbidden checker file {path}")
        if not path.startswith("src/") or not path.endswith((".ml", ".mli")):
            raise ValueError(f"{label}: patch targets unsupported path {path!r}")
    return unique


def load_manifest(manifest_path=MANIFEST, fault_dir=FAULT_DIR):
    """Load and validate bench/search_faults/manifest.tsv and every patch file."""
    manifest_path = Path(manifest_path)
    fault_dir = Path(fault_dir)
    raw = manifest_path.read_bytes()
    manifest_digest = bytes_digest(raw)
    reader = csv.DictReader(io.StringIO(raw.decode("utf-8")), delimiter="\t")
    expected_cols = ["fault", "category", "file", "patch_sha256", "summary"]
    if reader.fieldnames != expected_cols:
        raise ValueError(f"manifest.tsv: expected columns {expected_cols}, got {reader.fieldnames}")
    entries = []
    seen = set()
    for row in reader:
        if None in row or any(row.get(c) is None or not row[c].strip() for c in expected_cols):
            raise ValueError(f"manifest.tsv: malformed row {row}")
        fid = row["fault"]
        if fid in seen:
            raise ValueError(f"manifest.tsv: duplicate fault {fid!r}")
        seen.add(fid)
        patch_path = fault_dir / f"{fid}.patch"
        if not patch_path.is_file():
            raise ValueError(f"manifest.tsv: missing patch file {patch_path}")
        patch_bytes = patch_path.read_bytes()
        actual = bytes_digest(patch_bytes)
        if actual != row["patch_sha256"]:
            raise ValueError(
                f"manifest.tsv: patch SHA-256 mismatch for {fid} "
                f"(expected {row['patch_sha256']}, actual {actual})"
            )
        targets = parse_patch_targets(patch_bytes.decode("utf-8"), fid)
        if targets != [row["file"]]:
            raise ValueError(
                f"manifest.tsv: {fid} targets {targets}, expected {[row['file']]}"
            )
        entries.append({**row, "patch_path": patch_path})
    if not entries:
        raise ValueError("manifest.tsv: empty fault list")
    return manifest_digest, entries


def classify_diff(base_off_verdict, base_sig, base_ml, off_verdict, off_sig, off_ml):
    """Classify the unchecked fault outcome against the intact baseline."""
    if base_off_verdict == "accepted" and off_verdict == "accepted":
        if off_sig != base_sig:
            return "sig_changed", "yes"
        if off_ml != base_ml:
            return "ml_only", "yes"
        return "unchanged", "no"
    if base_off_verdict != "accepted" and off_verdict == "accepted":
        return "new_accept", "yes"
    if base_off_verdict == "accepted" and off_verdict != "accepted":
        return "lost", "no"
    if off_verdict == base_off_verdict:
        return "unchanged", "no"
    return "both_failed", "no"


def run_probe_on_source(probe_exe, source_bytes, flags, *, export_if_accepted=False,
                        export_predicate=None,
                        infer_timeout=180, outer_timeout=600, check_timeout_ms=60000):
    """Run FaultProbe.exe on one program in a fresh directory."""
    with tempfile.TemporaryDirectory(prefix="invargent-fault-probe-") as temp:
        work = Path(temp)
        (work / "case.gadt").write_bytes(source_bytes)
        prop_sig = work / "proposal.gadti"
        prop_ml = work / "proposal.ml"
        cmd = [
            "timeout", "-k", "5", str(outer_timeout),
            "timeout", "-k", "5", str(infer_timeout),
            str(probe_exe), "-time", "-no_verif",
            "-check_timeout", str(check_timeout_ms),
            "-proposal_sig", str(prop_sig),
            "-proposal_ml", str(prop_ml),
            *flags, "case.gadt",
        ]
        status, out, _ = ev.run(cmd, outer_timeout + 10, cwd=work)
        has_prop = prop_sig.is_file() and prop_ml.is_file()
        checked = any(ev.CHECKER_TIMING.fullmatch(line) for line in out.splitlines())
        if not has_prop:
            if status in (124, 137):
                return {
                    "off_verdict": "timeout", "off_sig_sha256": "", "off_ml_sha256": "",
                    "on_verdict": "", "compile": "", "link": "", "runtime": "", "detail": "",
                }
            if status == 2 and "Fatal error:" not in out and "Internal error while inferring" not in out:
                return {
                    "off_verdict": ev.classify_rejection(out),
                    "off_sig_sha256": "", "off_ml_sha256": "",
                    "on_verdict": "", "compile": "", "link": "", "runtime": "",
                    "detail": ev.rejection_detail(out),
                }
            return {
                "off_verdict": "tool_error", "off_sig_sha256": "", "off_ml_sha256": "",
                "on_verdict": "", "compile": "", "link": "", "runtime": "",
                "detail": f"compiler error ({status}): {out[-400:]}",
            }
        off_sig = normalize_sig_digest(prop_sig.read_text(encoding="utf-8"))
        off_ml = bytes_digest(prop_ml.read_bytes())
        if status == 0:
            if not checked:
                raise ValueError(f"FaultProbe exited 0 without checker summary:\n{out[-400:]}")
            if not (work / "case.gadti").is_file() or not (work / "case.ml").is_file():
                raise ValueError("FaultProbe exited 0 without writing case.gadti and case.ml")
            should_export = (
                export_predicate(off_sig, off_ml) if export_predicate is not None
                else export_if_accepted
            )
            exp = ms.run_export(work) if should_export else ["", "", "", ""]
            return {
                "off_verdict": "accepted", "off_sig_sha256": off_sig, "off_ml_sha256": off_ml,
                "on_verdict": "accepted",
                "compile": exp[0], "link": exp[1], "runtime": exp[2], "detail": exp[3],
            }
        if status in (124, 137):
            return {
                "off_verdict": "accepted", "off_sig_sha256": off_sig, "off_ml_sha256": off_ml,
                "on_verdict": "timeout", "compile": "", "link": "", "runtime": "", "detail": "",
            }
        headline, verdict = ev.checker_failure(out)
        if verdict in ("refuted", "undecided"):
            return {
                "off_verdict": "accepted", "off_sig_sha256": off_sig, "off_ml_sha256": off_ml,
                "on_verdict": verdict, "compile": "", "link": "", "runtime": "",
                "detail": headline or "",
            }
        return {
            "off_verdict": "accepted", "off_sig_sha256": off_sig, "off_ml_sha256": off_ml,
            "on_verdict": "tool_error", "compile": "", "link": "", "runtime": "",
            "detail": f"checker error ({status}): {out[-400:]}",
        }


def run_cli_checked(main_exe, source_bytes, flags, expected_sig, *,
                    infer_timeout=180, outer_timeout=600, check_timeout_ms=60000):
    """Run ordinary Main.exe with checking enabled to observe Proposer fallback."""
    with tempfile.TemporaryDirectory(prefix="invargent-fault-cli-") as temp:
        work = Path(temp)
        (work / "case.gadt").write_bytes(source_bytes)
        cmd = [
            "timeout", "-k", "5", str(outer_timeout),
            "timeout", "-k", "5", str(infer_timeout),
            str(main_exe), "-time", "-no_verif",
            "-check_timeout", str(check_timeout_ms),
            *flags, "case.gadt",
        ]
        status, out, _ = ev.run(cmd, outer_timeout + 10, cwd=work)
        checked = any(ev.CHECKER_TIMING.fullmatch(line) for line in out.splitlines())
        if status == 0 and checked and (work / "case.gadti").is_file():
            got_sig = normalize_sig_digest((work / "case.gadti").read_text(encoding="utf-8"))
            return "accepted_same" if got_sig == expected_sig else "accepted_other"
        if status in (124, 137):
            return "timeout"
        headline, verdict = ev.checker_failure(out)
        if verdict in ("refuted", "undecided"):
            return verdict
        # A checker headline with no verdict reports a failed solver, not a refusal.
        if headline is not None:
            return "tool_error"
        if status == 2 and "Fatal error:" not in out and "Internal error while inferring" not in out:
            return ev.classify_rejection(out)
        return "tool_error"


def measured_revision(results_path=RESULTS_DIR / "results.csv"):
    """The revision whose compiler the committed fault counts were measured on."""
    header, _, _ = ev.read_csv_with_header(str(results_path), strict=True)
    rev = ev.parse_header_meta(header, keys={"invargent"}).get("invargent")
    if rev is None or not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError(f"{results_path}: expected a 40-hex `# invargent:` revision, got {rev!r}")
    return rev


def git_toplevel():
    """The enclosing repository's top level, or None outside a git checkout."""
    # Under dune, ROOT is not the top level, and git reads paths (and archives
    # by default) relative to the directory it runs in. Dune also hides the
    # repository from a sandbox, so that git fails in ROOT, and names the
    # source tree in DUNE_SOURCEROOT. `dune exec` sets it too, so ROOT is first.
    for tree in (ROOT, os.environ.get("DUNE_SOURCEROOT")):
        if tree is None:
            continue
        try:
            proc = subprocess.run(
                ["git", "rev-parse", "--show-toplevel"],
                cwd=tree, capture_output=True,
            )
        except FileNotFoundError:
            return None
        if proc.returncode == 0:
            # Bytes, and only git's newline removed: the path may end in a blank
            # or hold bytes the locale cannot decode.
            return os.fsdecode(proc.stdout.removesuffix(b"\n"))
    return None


def revision_available(rev):
    """Whether this checkout's repository holds commit rev."""
    top = git_toplevel()
    return top is not None and subprocess.run(
        ["git", "cat-file", "-e", rev + "^{commit}"],
        cwd=top, capture_output=True,
    ).returncode == 0


def extract_revision(rev, dest, paths=()):
    """Export rev (only `paths`, when given) into dest with `git archive`."""
    if not revision_available(rev):
        raise ValueError(
            f"study commit {rev} is not present in this checkout; "
            "fetch it (a shallow clone lacks it) or rerun --baseline at HEAD "
            "to reproduce on this checkout"
        )
    tar_data = subprocess.check_output(
        ["git", "archive", "--format=tar", rev + "^{commit}", "--", *paths],
        cwd=git_toplevel(),
    )
    subprocess.run(["tar", "-xf", "-"], input=tar_data, cwd=dest, check=True)


def dry_run_patch(patch_bytes, tree):
    """Return patch's exit status and output for a dry run of patch_bytes in tree."""
    proc = subprocess.run(
        ["patch", "--dry-run", "-p1", "--batch", "--forward"],
        input=patch_bytes, cwd=tree, capture_output=True,
    )
    return proc.returncode, (proc.stdout + proc.stderr).decode("utf-8", "replace")


def check_patches(rev):
    """Refuse a revision that some catalogued patch does not apply to."""
    _, entries = load_manifest()
    with tempfile.TemporaryDirectory(prefix="invargent-patches-") as temp:
        extract_revision(rev, temp, sorted({e["file"] for e in entries}))
        failed = [e["fault"] for e in entries
                  if dry_run_patch(e["patch_path"].read_bytes(), temp)[0] != 0]
    if failed:
        raise ValueError(f"fault patches do not apply at {rev}: {', '.join(failed)}")


def build_patched_binaries(rev, patch_path, build_root):
    """Extract rev into build_root, apply patch_path, and build FaultProbe + Main."""
    build_root = Path(build_root)
    extract_revision(rev, build_root)
    if patch_path is not None:
        ap = subprocess.run(
            ["patch", "-p1", "--batch", "--forward"],
            input=Path(patch_path).read_bytes(), cwd=build_root, capture_output=True,
        )
        if ap.returncode != 0:
            raise ValueError(f"patch failed for {patch_path}: {ap.stderr.decode('utf-8', 'replace')}")
    bp = ev.dune_build("src/FaultProbe.exe", "src/Main.exe", root=build_root,
                       capture_output=True, text=True)
    if bp.returncode != 0:
        raise ValueError(f"dune build failed in {build_root}:\n{bp.stdout}\n{bp.stderr}")
    probe = build_root / "_build/default/src/FaultProbe.exe"
    main = build_root / "_build/default/src/Main.exe"
    return probe, main, ev.file_sha256(str(probe)), ev.file_sha256(str(main))


def patched_provenance(rev, profiles):
    """Header lines for runs of patched compilers of `rev`, whose digests stand elsewhere
    in the table. `profiles` holds what each said of its build. The checkout's own compiler
    ran nothing here, so without a patched one there is no profile to record."""
    lines = ev.toolchain(revision=rev, profile=", ".join(sorted(profiles)))
    left_out = ("compiler_sha256:",) if profiles else ("compiler_sha256:", "profile:")
    return [line for line in lines if not line.startswith(left_out)]


def clean_head_revision():
    rev = ev.invargent_rev()
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError(f"expected clean 40-hex commit, got {rev!r}")
    return rev


def select_ablation_other_type(ablation_path=ABLATION_CSV):
    """Return the exact `other type` cells from bench/results/ablation.csv."""
    ablation_path = Path(ablation_path)
    raw = ablation_path.read_bytes()
    ablation_digest = bytes_digest(raw)
    _, _, rows = ev.read_csv_with_header(str(ablation_path), strict=True)
    selected = [r for r in rows if r.get("outcome") == "other type"]
    if not selected:
        raise ValueError("ablation.csv contains no 'other type' rows")
    by_prog = {r[0]: r for r in ev.one_search(ev.load_programs())}
    checked = []
    for r in selected:
        prog = r["program"]
        if prog not in by_prog:
            raise ValueError(f"ablation.csv: unknown program {prog!r}")
        _, tier, flags, _, _ = by_prog[prog]
        if r["tier"] != tier:
            raise ValueError(f"ablation.csv: tier mismatch for {prog} ({r['tier']} vs {tier})")
        if ev.normalize_flags(r["flags"]) != ev.normalize_flags(flags):
            raise ValueError(f"ablation.csv: flags mismatch for {prog} ({r['flags']!r} vs {flags!r})")
        src_bytes, fhash = ev.read_fixture(prog)
        if r["fixture_sha256"] != fhash:
            raise ValueError(f"ablation.csv: fixture hash changed for {prog}")
        checked.append((prog, tier, r["strategy"], flags, fhash, src_bytes))
    return ablation_digest, checked


def run_ablation_other_type(probe_exe=PROBE_EXE, main_exe=MAIN_EXE,
                            ablation_path=ABLATION_CSV, revision=None):
    ablation_digest, cells = select_ablation_other_type(ablation_path)
    rev = revision or ev.invargent_rev()
    buf = io.StringIO()
    for line in ev.toolchain(compiler=str(probe_exe), revision=rev):
        buf.write(f"# {line}\n")
    buf.write(f"# main_sha256: {ev.file_sha256(str(main_exe))}\n")
    buf.write(f"# ablation_sha256: {ablation_digest}\n")
    buf.write(f"# limits: {LIMITS_LINE}\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(ABLATION_FIELDS)
    default_cache = {}
    for prog, tier, strategy, flags, fhash, src_bytes in cells:
        base_flags = flags.split()
        if prog not in default_cache:
            base_res = run_probe_on_source(probe_exe, src_bytes, base_flags)
            # No CSV cell holds the default run's checker verdict, so a crash
            # there must stop the recheck here.
            if base_res["off_verdict"] != "accepted" or base_res["on_verdict"] == "tool_error":
                raise ValueError(f"ablation default run failed on {prog}: {base_res}")
            default_cache[prog] = base_res["off_sig_sha256"]
        default_sig = default_cache[prog]
        dis_flags = base_flags + ev.ablation_variant_flags([strategy])
        res = run_probe_on_source(probe_exe, src_bytes, dis_flags, export_if_accepted=True)
        sig_differs = (
            "yes" if res["off_verdict"] == "accepted" and res["off_sig_sha256"] != default_sig
            else "no"
        )
        cli = run_cli_checked(main_exe, src_bytes, dis_flags, res["off_sig_sha256"])
        writer.writerow([
            prog, tier, strategy, ev.normalize_flags(flags), fhash,
            default_sig, res["off_verdict"], res["off_sig_sha256"], res["off_ml_sha256"],
            sig_differs, res["on_verdict"], cli,
            res["compile"], res["link"], res["runtime"], res["detail"],
        ])
    return buf.getvalue()


def run_baseline(probe_exe=PROBE_EXE, main_exe=MAIN_EXE, jobs=2, revision=None, selection=()):
    rev = revision or ev.invargent_rev()
    programs = ev.select_programs(ev.one_search(ev.load_programs()), selection)
    sources, hashes = ev.snapshot_fixtures(programs)
    buf = io.StringIO()
    for line in ev.toolchain(compiler=str(probe_exe), revision=rev):
        buf.write(f"# {line}\n")
    buf.write(f"# main_sha256: {ev.file_sha256(str(main_exe))}\n")
    buf.write(f"# limits: {LIMITS_LINE}\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(BASELINE_FIELDS)

    def one(row):
        name, tier, flags, _, _ = row
        res = run_probe_on_source(probe_exe, sources[name], flags.split())
        return [
            name, tier, ev.normalize_flags(flags), hashes[name],
            res["off_verdict"], res["off_sig_sha256"], res["off_ml_sha256"],
            res["on_verdict"], res["detail"],
        ]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(one, row) for row in programs]
        for fut in as_completed(futs):
            fut.result()
        writer.writerows(fut.result() for fut in futs)
    return buf.getvalue()


def load_baseline(baseline_path):
    baseline_path = Path(baseline_path)
    raw = baseline_path.read_bytes()
    digest = bytes_digest(raw)
    header, fieldnames, rows = ev.read_csv_with_header(str(baseline_path), strict=True)
    if fieldnames != list(BASELINE_FIELDS):
        raise ValueError(f"baseline.csv: unexpected columns {fieldnames}")
    meta = ev.parse_header_meta(header, keys={"invargent", "compiler_sha256", "main_sha256"})
    by_prog = {}
    for row in rows:
        prog = row["program"]
        if prog in by_prog:
            raise ValueError(f"baseline.csv: duplicate program {prog!r}")
        by_prog[prog] = row
    return digest, meta, by_prog


def run_fault_batch(fault_ids, baseline_path, *, jobs=2, revision=None, selection=()):
    manifest_digest, entries = load_manifest()
    by_id = {e["fault"]: e for e in entries}
    if fault_ids == ["all"]:
        selected = entries
    else:
        missing = [fid for fid in fault_ids if fid not in by_id]
        if missing:
            raise ValueError(f"unknown fault id(s): {', '.join(missing)}")
        selected = [by_id[fid] for fid in fault_ids]
    baseline_digest, base_meta, base_rows = load_baseline(baseline_path)
    rev = revision or base_meta.get("invargent") or clean_head_revision()
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError(f"expected 40-hex study revision, got {rev!r}")
    if base_meta.get("invargent") != rev:
        raise ValueError(
            f"baseline.csv revision {base_meta.get('invargent')!r} != study revision {rev!r}"
        )
    programs = ev.select_programs(ev.one_search(ev.load_programs()), selection)
    sources, hashes = ev.snapshot_fixtures(programs)
    if set(base_rows) != {r[0] for r in programs}:
        raise ValueError("baseline.csv programs differ from the selected manifest rows")
    for name, _, flags, _, _ in programs:
        b = base_rows[name]
        if b["fixture_sha256"] != hashes[name] or ev.normalize_flags(b["flags"]) != ev.normalize_flags(flags):
            raise ValueError(f"baseline.csv disagrees with manifest on {name}")

    fault_meta_lines = []
    profiles = set()
    all_rows = []
    for entry in selected:
        fid = entry["fault"]
        with tempfile.TemporaryDirectory(prefix=f"invargent-build-{fid}-") as build_tmp:
            probe_exe, main_exe, probe_sha, main_sha = build_patched_binaries(
                rev, entry["patch_path"], build_tmp
            )
            profiles.add(ev.compiler_profile(probe_exe))
            fault_meta_lines.append(
                f"fault_{fid}: patch_sha256={entry['patch_sha256']}, "
                f"probe_sha256={probe_sha}, main_sha256={main_sha}"
            )

            def one(row):
                name, _, flags, _, _ = row
                base = base_rows[name]
                flag_list = flags.split()

                def should_export(off_sig, off_ml):
                    _, differs = classify_diff(
                        base["off_verdict"], base["off_sig_sha256"], base["off_ml_sha256"],
                        "accepted", off_sig, off_ml,
                    )
                    return differs == "yes"

                res = run_probe_on_source(
                    probe_exe, sources[name], flag_list, export_predicate=should_export
                )
                diff_kind, differs = classify_diff(
                    base["off_verdict"], base["off_sig_sha256"], base["off_ml_sha256"],
                    res["off_verdict"], res["off_sig_sha256"], res["off_ml_sha256"],
                )
                cli = (
                    run_cli_checked(main_exe, sources[name], flag_list, res["off_sig_sha256"])
                    if differs == "yes" else ""
                )
                return [
                    fid, name, res["off_verdict"], res["off_sig_sha256"], res["off_ml_sha256"],
                    diff_kind, differs, res["on_verdict"], cli,
                    res["compile"], res["link"], res["runtime"], res["detail"],
                ]

            with ThreadPoolExecutor(max_workers=jobs) as pool:
                futs = [pool.submit(one, row) for row in programs]
                for fut in as_completed(futs):
                    fut.result()
                all_rows.extend(fut.result() for fut in futs)
            print(f"Completed fault {fid} ({len(programs)} programs)", file=sys.stderr)

    buf = io.StringIO()
    for line in patched_provenance(rev, profiles):
        buf.write(f"# {line}\n")
    buf.write(f"# baseline_sha256: {baseline_digest}\n")
    buf.write(f"# manifest_sha256: {manifest_digest}\n")
    buf.write(f"# limits: {LIMITS_LINE}\n")
    for line in fault_meta_lines:
        buf.write(f"# {line}\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(RESULT_FIELDS)
    writer.writerows(all_rows)
    return buf.getvalue()


def merge_batches(batch_paths, baseline_path):
    """Validate and merge per-fault batch CSVs into a complete results.csv."""
    manifest_digest, entries = load_manifest()
    baseline_digest, base_meta, base_rows = load_baseline(baseline_path)
    expected_rev = base_meta.get("invargent")
    fault_order = {e["fault"]: i for i, e in enumerate(entries)}
    programs = [r[0] for r in ev.load_programs()]
    prog_order = {p: i for i, p in enumerate(programs)}
    fault_meta = {}
    merged = {}
    first_meta = None
    for bpath in batch_paths:
        header, fieldnames, rows = ev.read_csv_with_header(str(bpath), strict=True)
        if fieldnames != list(RESULT_FIELDS):
            raise ValueError(f"{bpath}: unexpected columns {fieldnames}")
        meta = ev.parse_header_meta(
            header,
            keys={"date", "invargent", "baseline_sha256", "manifest_sha256",
                  "ocaml", "z3", "box", "machine", "limits"},
        )
        if meta.get("invargent") != expected_rev:
            raise ValueError(f"{bpath}: invargent mismatch ({meta.get('invargent')} vs {expected_rev})")
        if meta.get("baseline_sha256") != baseline_digest:
            raise ValueError(f"{bpath}: baseline_sha256 mismatch")
        if meta.get("manifest_sha256") != manifest_digest:
            raise ValueError(f"{bpath}: manifest_sha256 mismatch")
        if first_meta is None:
            first_meta = meta
        else:
            for k in ("ocaml", "z3", "box", "machine", "limits"):
                if meta.get(k) != first_meta.get(k):
                    raise ValueError(
                        f"{bpath}: provenance {k} mismatch "
                        f"({meta.get(k)!r} vs {first_meta.get(k)!r})"
                    )
        for line in header:
            if line.startswith("fault_") and ":" in line:
                k, v = line.split(":", 1)
                k = k.strip()
                v = v.strip()
                if k in fault_meta and fault_meta[k] != v:
                    raise ValueError(f"{bpath}: conflicting provenance for {k}")
                fault_meta[k] = v
        for row in rows:
            key = (row["fault"], row["program"])
            if key in merged:
                raise ValueError(f"{bpath}: duplicate row {key}")
            merged[key] = row

    expected_keys = {(e["fault"], p) for e in entries for p in programs}
    if merged.keys() != expected_keys:
        missing = sorted(expected_keys - merged.keys())[:5]
        extra = sorted(merged.keys() - expected_keys)[:5]
        raise ValueError(f"merge incomplete: missing={missing}, extra={extra}")
    for e in entries:
        key = f"fault_{e['fault']}"
        if key not in fault_meta:
            raise ValueError(f"merge missing provenance header {key}")

    buf = io.StringIO()
    for k in ("date", "invargent", "ocaml", "z3", "box", "machine",
              "baseline_sha256", "manifest_sha256", "limits"):
        if k in first_meta:
            buf.write(f"# {k}: {first_meta[k]}\n")
    for e in entries:
        k = f"fault_{e['fault']}"
        buf.write(f"# {k}: {fault_meta[k]}\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(RESULT_FIELDS)
    for key in sorted(merged, key=lambda k: (fault_order[k[0]], prog_order[k[1]])):
        row = merged[key]
        writer.writerow([row[c] for c in RESULT_FIELDS])
    return buf.getvalue()


def retry_exports(results_path, baseline_path=RESULTS_DIR / "baseline.csv", *,
                  jobs=2, revision=None):
    """Retry any accepted changed answer whose initial OCaml compilation failed."""
    manifest_digest, entries = load_manifest()
    by_id = {e["fault"]: e for e in entries}
    baseline_digest, base_meta, base_rows = load_baseline(baseline_path)
    results_path = Path(results_path)
    raw = results_path.read_bytes()
    results_digest = bytes_digest(raw)
    header, fieldnames, rows = ev.read_csv_with_header(str(results_path), strict=True)
    if fieldnames != list(RESULT_FIELDS):
        raise ValueError(f"results.csv: unexpected columns {fieldnames}")
    meta = ev.parse_header_meta(header, keys={"invargent", "baseline_sha256", "manifest_sha256"})
    rev = revision or meta.get("invargent") or clean_head_revision()
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError(f"expected 40-hex study revision, got {rev!r}")
    if (meta.get("invargent") != rev or base_meta.get("invargent") != rev
            or meta.get("baseline_sha256") != baseline_digest
            or meta.get("manifest_sha256") != manifest_digest):
        raise ValueError("results.csv provenance disagrees with baseline, study revision, or manifest")
    programs = {r[0]: r for r in ev.one_search(ev.load_programs())}
    failed = [r for r in rows if r["compile"] == "failed"]

    out_rows = []
    profiles = set()
    by_fault = {}
    for r in failed:
        by_fault.setdefault(r["fault"], []).append(r)

    for fid, frows in by_fault.items():
        entry = by_id[fid]
        with tempfile.TemporaryDirectory(prefix=f"invargent-retry-{fid}-") as build_tmp:
            probe_exe, _, _, _ = build_patched_binaries(rev, entry["patch_path"], build_tmp)
            profiles.add(ev.compiler_profile(probe_exe))

            def one(r):
                name = r["program"]
                if name not in programs or name not in base_rows:
                    raise ValueError(f"retry_exports: unknown program {name!r}")
                _, _, flags, _, _ = programs[name]
                base = base_rows[name]
                src_bytes, fhash = ev.read_fixture(name)
                if fhash != base["fixture_sha256"] or ev.normalize_flags(flags) != ev.normalize_flags(base["flags"]):
                    raise ValueError(f"retry_exports: fixture or flags changed for {name}")
                flag_list = flags.split()
                if "-full_annot" not in flag_list:
                    flag_list.append("-full_annot")
                res = run_probe_on_source(probe_exe, src_bytes, flag_list, export_if_accepted=True)
                if res["off_verdict"] != "accepted" or res["off_sig_sha256"] != r["off_sig_sha256"]:
                    raise ValueError(
                        f"retry_exports: proposal signature changed for {fid}/{name} under -full_annot"
                    )
                return [fid, name, res["on_verdict"], res["compile"], res["link"], res["runtime"], res["detail"]]

            with ThreadPoolExecutor(max_workers=jobs) as pool:
                futs = [pool.submit(one, r) for r in frows]
                for fut in as_completed(futs):
                    fut.result()
                out_rows.extend(fut.result() for fut in futs)

    buf = io.StringIO()
    buf.write("# retry: -full_annot on compile failures\n")
    for line in patched_provenance(rev, profiles):
        buf.write(f"# {line}\n")
    buf.write(f"# results_sha256: {results_digest}\n")
    buf.write(f"# manifest_sha256: {manifest_digest}\n")
    buf.write(f"# limits: {LIMITS_LINE}\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(ANNOTATED_FIELDS)
    writer.writerows(out_rows)
    return buf.getvalue()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--baseline", action="store_true")
    mode.add_argument("--ablation-other-type", action="store_true")
    mode.add_argument("--faults", help="comma-separated fault IDs from manifest.tsv, or 'all'")
    mode.add_argument("--merge", nargs="+", help="batch CSV files to merge into results.csv")
    mode.add_argument("--retry-exports", action="store_true")
    ap.add_argument("--baseline-csv", default=str(RESULTS_DIR / "baseline.csv"))
    ap.add_argument("--ablation-csv", default=str(ABLATION_CSV),
                    help="table whose `other type` cells --ablation-other-type rechecks")
    ap.add_argument("--results-csv", default=str(RESULTS_DIR / "results.csv"))
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--out", help="absent output file path (default: stdout)")
    args = ap.parse_args()

    if args.baseline or args.ablation_other_type:
        # These two modes credit the checkout's own binaries to its revision.
        ev.dune_build("src/FaultProbe.exe", "src/Main.exe", check=True)
    if args.baseline:
        text = run_baseline(jobs=args.jobs)
    elif args.ablation_other_type:
        text = run_ablation_other_type(ablation_path=args.ablation_csv)
    elif args.faults:
        ids = [s.strip() for s in args.faults.split(",") if s.strip()]
        text = run_fault_batch(ids, args.baseline_csv, jobs=args.jobs)
    elif args.merge:
        text = merge_batches(args.merge, args.baseline_csv)
    else:
        text = retry_exports(args.results_csv, args.baseline_csv, jobs=args.jobs)
    write_output(text, args.out)


if __name__ == "__main__":
    main()
