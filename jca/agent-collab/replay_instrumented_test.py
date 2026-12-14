"""Unit tests for replay_instrumented.py (runs standalone under replay-all.py)."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import replay_instrumented as ri


def load_replay_all():
    spec = importlib.util.spec_from_file_location("replay_all_check", HERE / "replay-all.py")
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def test_ocaml5_compat_rewriter():
    sample = (
        '(* comment with "nonrec *)" and nonrec and Pervasives.compare *)\n'
        'let c = \'"\' in\n'
        'let fmt = "@[<2>nonrec=%b;@]" in\n'
        'let f nonrec = (Pervasives.compare, Array.create 1 0, '
        'String.capitalize "a", String.uncapitalize "A", nonrec) in\n'
        'let nested = (* outer (* inner "nonrec" *) nonrec *) nonrec in\n'
        'f nested\n'
    )
    rewritten = ri.rewrite_ocaml5_compat(sample)
    assert '(* comment with "nonrec *)" and nonrec and Pervasives.compare *)' in rewritten
    assert 'let c = \'"\' in' in rewritten
    assert 'let fmt = "@[<2>nonrec=%b;@]" in' in rewritten
    assert "let f nonrecursive_branch = (Stdlib.compare, Array.make 1 0, " in rewritten
    assert 'String.capitalize_ascii "a", String.uncapitalize_ascii "A", nonrecursive_branch) in' in rewritten
    assert '(* outer (* inner "nonrec" *) nonrec *) nonrecursive_branch in' in rewritten


def test_inventory_and_replay_all_registration():
    replay_all = load_replay_all()
    assert "replay_instrumented.py" in replay_all.SELF
    planned, skipped = replay_all.plan_python_checks(None, lambda name: name == "replay_instrumented.py")
    assert planned == [] and skipped == [], (planned, skipped)

    for patch in ri.ALL_PATCHES:
        assert (HERE / patch).is_file(), f"Missing patch file: {patch}"
    for driver in ri.DRIVERS.values():
        assert (HERE / driver).is_file(), f"Missing driver file: {driver}"
    assert (HERE / "thesis-review-39-numeric.ml").is_file()

    for short, full in ri.PINNED_REVISIONS.items():
        proc = subprocess.run(
            ["git", "-C", str(ri.REPO_ROOT), "rev-parse", "--verify", f"{full}^{{commit}}"],
            text=True,
            capture_output=True,
            check=True,
        )
        assert proc.stdout.strip() == full and full.startswith(short)

    proc = subprocess.run(
        ["git", "-C", str(ri.REPO_ROOT), "rev-parse", "--verify", f"{ri.PRE_MIGRATION_FIXTURE_REV}^{{commit}}"],
        text=True,
        capture_output=True,
        check=True,
    )
    assert proc.stdout.strip() == ri.PRE_MIGRATION_FIXTURE_REV


def test_patch_applicability_positive_and_negative():
    # Positive controls at pinned revisions
    r34 = ri.check_patch_series("72c1ec3", (*ri.PATCHES_22_26, "thesis-review-34-keys.patch"))
    assert r34["status"] == "reproduced_with_offset", r34
    assert r34["patches"][-1]["status"] == "reproduced", r34["patches"][-1]

    r40_rows = ri.check_patch_series("ea0cf2c", ("thesis-review-40-rows.patch",))
    assert r40_rows["status"] == "reproduced", r40_rows

    # Negative control against current HEAD: every historical patch is inapplicable
    for patch in ri.ALL_PATCHES:
        res = ri.check_patch_series("HEAD", (patch,))
        assert res["status"] == "inapplicable_patch", (patch, res)


def test_guards_and_outcome_classification():
    # Work dir inside worktree must be refused
    try:
        ri.assert_outside_repo(HERE / "tmp-work")
    except ValueError:
        pass
    else:
        raise AssertionError("assert_outside_repo did not refuse a path inside the worktree")

    # Fresh output dir check must refuse stale .ml or .gadti files
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        ri.assert_fresh_output_dir(d)
        (d / "stale.ml").write_text("let () = ()\n", encoding="utf-8")
        try:
            ri.assert_fresh_output_dir(d)
        except RuntimeError as exc:
            assert "stale.ml" in str(exc)
        else:
            raise AssertionError("assert_fresh_output_dir did not reject stale.ml")

    # Outcome classifier distinguishes timeout, input drift, missing marker, and pass
    assert ri.classify_run_outcome(rc=124, timed_out=True, output="") == "timeout"
    drift_err = "Contradiction in type: Type mismatch\ntypes involved:\nInteger n55\nNum 4\n"
    assert ri.classify_run_outcome(rc=2, timed_out=False, output=drift_err, expected_rc=0) == "input_syntax_drift"
    assert (
        ri.classify_run_outcome(
            rc=0,
            timed_out=False,
            output="all done without trace",
            expected_rc=0,
            required_patterns=(r"^ADMISSION_ROUND 0 2$",),
        )
        == "changed_result"
    )
    assert (
        ri.classify_run_outcome(
            rc=2,
            timed_out=False,
            output="KEY_COUNT 2\nADMISSION_ROUND 0 2\nType mismatch\n",
            expected_rc=2,
            required_patterns=(r"^KEY_COUNT 2$", r"^ADMISSION_ROUND 0 2$", r"Type mismatch"),
        )
        == "reproduced"
    )


def main():
    test_ocaml5_compat_rewriter()
    test_inventory_and_replay_all_registration()
    test_patch_applicability_positive_and_negative()
    test_guards_and_outcome_classification()
    print("Checked OCaml 5 compat rewriter, inventory, patch applicability, stale-output guard, and outcome classifier.")


if __name__ == "__main__":
    main()
