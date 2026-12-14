"""Unit tests for replay_instrumented.py (runs standalone under replay-all.py)."""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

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


def has_git_commit(sha: str) -> bool:
    proc = subprocess.run(
        ["git", "-C", str(ri.REPO_ROOT), "rev-parse", "--verify", "--quiet", f"{sha}^{{commit}}"],
        text=True,
        capture_output=True,
    )
    return proc.returncode == 0 and proc.stdout.strip() == sha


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


def test_patch_applicability_and_isolation():
    # Negative control against current HEAD always works even in a shallow clone.
    for patch in ri.ALL_PATCHES:
        res = ri.check_patch_series("HEAD", (patch,))
        assert res["status"] == "inapplicable_patch", (patch, res)

    # Patch isolation: applying inside a nested subdirectory of another git repo
    # must still apply to the exported tree instead of silently skipping paths.
    with TemporaryDirectory() as outer_tmp:
        outer = Path(outer_tmp)
        subprocess.run(["git", "init", "-q"], cwd=outer, check=True)
        nested = outer / "sub/export"
        nested.mkdir(parents=True)
        (nested / "foo.txt").write_text("alpha\nbeta\n", encoding="utf-8")
        patch_file = outer / "test.patch"
        patch_file.write_text(
            "--- a/foo.txt\n+++ b/foo.txt\n@@ -1,2 +1,2 @@\n alpha\n-beta\n+gamma\n",
            encoding="utf-8",
        )
        records = ri.apply_patches_isolated(nested, ("test.patch",), collab_dir=outer)
        assert len(records) == 1 and records[0]["status"] == "reproduced", records
        assert (nested / "foo.txt").read_text(encoding="utf-8") == "alpha\ngamma\n"
        assert not (nested / ".git").exists()

    # History-dependent checks run when pinned historical commits are present;
    # in a shallow checkout they skip cleanly instead of breaking default replay.
    all_pinned = [*ri.PINNED_REVISIONS.values(), ri.PRE_MIGRATION_FIXTURE_REV]
    if all(has_git_commit(sha) for sha in all_pinned):
        r34 = ri.check_patch_series("72c1ec3", (*ri.PATCHES_22_26, "thesis-review-34-keys.patch"))
        assert r34["status"] == "reproduced_with_offset", r34
        assert r34["patches"][-1]["status"] == "reproduced", r34["patches"][-1]

        r40_rows = ri.check_patch_series("ea0cf2c", ("thesis-review-40-rows.patch",))
        assert r40_rows["status"] == "reproduced", r40_rows
    else:
        print("Skipped pinned historical commit checks (shallow checkout without historical objects).", flush=True)


def test_guards_classification_and_verdicts():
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

    # Strict historical environment strips inherited replay-mode variables
    env = ri.strict_historical_env(
        {"JCA_TRACE_DEMAND": "1"},
        base={
            "PATH": "/usr/bin",
            "JCA_COMPILER_REVISION": "deadbeef",
            "JCA_SAVE_PROGRAMS": "/tmp/x",
            "JCA_CHECK_TIMEOUT_MS": "60000",
        },
    )
    assert "JCA_COMPILER_REVISION" not in env and "JCA_SAVE_PROGRAMS" not in env
    assert env["JCA_TRACE_DEMAND"] == "1"

    # Outcome classifier distinguishes timeout, input drift, exact marker line, and pass
    assert ri.classify_run_outcome(rc=124, timed_out=True, output="") == "timeout"
    drift_err = "Contradiction in type: Type mismatch\ntypes involved:\nInteger n55\nNum 4\n"
    assert ri.classify_run_outcome(rc=2, timed_out=False, output=drift_err, expected_rc=0) == "input_syntax_drift"
    assert (
        ri.classify_run_outcome(
            rc=0,
            timed_out=False,
            output="refuting cases projected 10\n",
            expected_rc=0,
            required_patterns=(r"^refuting cases projected 1$",),
        )
        == "changed_result"
    )
    assert (
        ri.classify_run_outcome(
            rc=0,
            timed_out=False,
            output="refuting cases projected 1\n",
            expected_rc=0,
            required_patterns=(r"^refuting cases projected 1$",),
        )
        == "reproduced"
    )

    # Review 35 budget sweep validator catches licensed proposals, true jumps, and 40 vs 10000 diffs
    good_b = {"status": "reproduced", "key_counts": ["0", "2", "2"], "admission_rounds": ["0 1", "0 2"], "jumps_true": 0}
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": good_b, "40": good_b, "10000": good_b},
        diff_2_40_lines=81,
        diff_40_10000_lines=0,
    ) == "reproduced"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": good_b, "40": good_b, "10000": good_b},
        diff_2_40_lines=81,
        diff_40_10000_lines=1,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": good_b, "40": {**good_b, "admission_rounds": ["1 1", "0 2"]}, "10000": good_b},
        diff_2_40_lines=0,
        diff_40_10000_lines=0,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": {**good_b, "jumps_true": 1}, "40": good_b, "10000": good_b},
        diff_2_40_lines=0,
        diff_40_10000_lines=0,
    ) == "changed_result"

    # Overall report exit verdict checks every section while allowing expected raw build_failure
    assert not ri.report_has_failures({
        "patch_applicability": [
            {"build": "ea0cf2c-rows", "status": "reproduced"},
            {"build": "HEAD-all-individual", "checks": [{"status": "inapplicable_patch"}]},
        ],
        "builds": [
            {"name": "72c1ec3-raw-nocompat", "status": "build_failure"},
            {"name": "72c1ec3-control", "status": "reproduced"},
        ],
        "runs": [{"name": "r34_full", "status": "reproduced"}],
        "review_35_budgets": {"b56ec02-trace:plain": {"status": "reproduced"}},
        "negative_controls": [{"name": "r40_rows_unpatched", "status": "negative_control_passed"}],
        "current_compiler_comparison": {"rc": 0, "timed_out": False},
    })
    assert ri.report_has_failures({"builds": [{"name": "72c1ec3-control", "status": "build_failure"}]})
    assert ri.report_has_failures({"patch_applicability": [{"build": "ea0cf2c-rows", "status": "inapplicable_patch"}]})
    assert ri.report_has_failures({"review_35_budgets": {"b56ec02-trace:plain": {"status": "changed_result"}}})
    assert ri.report_has_failures({"current_compiler_comparison": {"rc": 1, "timed_out": False}})


def test_process_group_killed_on_timeout():
    with TemporaryDirectory() as tmp:
        pid_file = Path(tmp) / "child.pid"
        script = (
            "import pathlib, subprocess, sys, time\n"
            f"p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
            f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid), encoding='utf-8')\n"
            "time.sleep(60)\n"
        )
        res = ri.run_bounded([sys.executable, "-c", script], cwd=Path(tmp), timeout=1)
        assert res["timed_out"] and res["rc"] == 124
        if pid_file.exists():
            child_pid = int(pid_file.read_text(encoding="utf-8").strip())
            # Give the OS a brief moment to reap the killed descendant.
            deadline = time.monotonic() + 2.0
            alive = True
            while time.monotonic() < deadline:
                try:
                    os.kill(child_pid, 0)
                    time.sleep(0.05)
                except ProcessLookupError:
                    alive = False
                    break
            assert not alive, f"Descendant process {child_pid} survived timeout"


def main():
    test_ocaml5_compat_rewriter()
    test_inventory_and_replay_all_registration()
    test_patch_applicability_and_isolation()
    test_guards_classification_and_verdicts()
    test_process_group_killed_on_timeout()
    print("Checked OCaml 5 compat rewriter, inventory, isolated patch checks, guards, verdicts, and process-group timeouts.")


if __name__ == "__main__":
    main()
