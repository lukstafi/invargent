"""Unit tests for replay_instrumented.py (runs standalone under replay-all.py)."""

from __future__ import annotations

from contextlib import redirect_stderr
import importlib.util
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_support
replay_support.require_python(__file__, *replay_support.INSTRUMENTED_TEST_PYTHON)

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


def is_pid_running(pid: int) -> bool:
    """Return False when `pid` is absent or a terminated zombie awaiting PID 1 reaping."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        pass
    proc = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], text=True, capture_output=True, check=False)
    stat = proc.stdout.strip()
    if not stat or stat.startswith("Z"):
        return False
    return True


def wait_until_stopped(pid: int, timeout_s: float = 2.0) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if not is_pid_running(pid):
            return True
        time.sleep(0.05)
    return not is_pid_running(pid)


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
        assert len(full) == 40 and full.startswith(short)
        assert ri.resolve_pinned_revision(short) == full


def test_patch_applicability_and_isolation():
    for patch in ri.ALL_PATCHES:
        res = ri.check_patch_series("HEAD", (patch,))
        assert res["status"] == "inapplicable_patch", (patch, res)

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

    all_pinned = [*ri.PINNED_REVISIONS.values(), ri.PRE_MIGRATION_FIXTURE_REV]
    if all(has_git_commit(sha) for sha in all_pinned):
        r34 = ri.check_patch_series("72c1ec3", (*ri.PATCHES_22_26, "thesis-review-34-keys.patch"))
        assert r34["revision"] == ri.PINNED_REVISIONS["72c1ec3"]
        assert r34["status"] == "reproduced_with_offset", r34
        assert r34["patches"][-1]["status"] == "reproduced", r34["patches"][-1]

        r40_rows = ri.check_patch_series("ea0cf2c", ("thesis-review-40-rows.patch",))
        assert r40_rows["revision"] == ri.PINNED_REVISIONS["ea0cf2c"]
        assert r40_rows["status"] == "reproduced", r40_rows
    elif os.environ.get("GITHUB_ACTIONS") == "true":
        # CI's job clones the full history, so a skip there would hide a broken check.
        raise AssertionError("the pinned historical commits are missing from CI's checkout")
    else:
        print("Skipped pinned historical commit checks (shallow checkout without historical objects).", flush=True)


def test_guards_classification_and_verdicts():
    try:
        ri.assert_outside_repo(HERE / "tmp-work")
    except ValueError:
        pass
    else:
        raise AssertionError("assert_outside_repo did not refuse a path inside the worktree")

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

    env = ri.strict_historical_env(
        {"JCA_TRACE_DEMAND": "1"},
        base={
            "PATH": "/usr/bin",
            "JCA_COMPILER_REVISION": "deadbeef",
            "JCA_SAVE_PROGRAMS": "/tmp/x",
            "JCA_CHECK_TIMEOUT_MS": "60000",
            "JCA_TRACE_INTERFACE": "1",
            "JCA_TRACE_CUT_LIMIT": "5",
            "JCA_TRACE_LIVE_GUARD": "1",
            "PYTHONOPTIMIZE": "2",
        },
    )
    assert "JCA_COMPILER_REVISION" not in env
    assert "JCA_SAVE_PROGRAMS" not in env
    assert "JCA_TRACE_INTERFACE" not in env
    assert "JCA_TRACE_CUT_LIMIT" not in env
    assert "JCA_TRACE_LIVE_GUARD" not in env
    assert "PYTHONOPTIMIZE" not in env
    assert env["JCA_TRACE_DEMAND"] == "1"

    # Parent os.environ control: JCA_TRACE_INTERFACE set in os.environ is stripped by default.
    saved_iface = os.environ.get("JCA_TRACE_INTERFACE")
    os.environ["JCA_TRACE_INTERFACE"] = "1"
    try:
        from_parent = ri.strict_historical_env({"JCA_TRACE_DEMAND": "1"})
        assert "JCA_TRACE_INTERFACE" not in from_parent
        assert from_parent["JCA_TRACE_DEMAND"] == "1"
    finally:
        if saved_iface is None:
            os.environ.pop("JCA_TRACE_INTERFACE", None)
        else:
            os.environ["JCA_TRACE_INTERFACE"] = saved_iface

    # Interleaved INTERFACE diagnostic between TRACE enter 3 and TRACE update 3 still counts pass 3.
    interleaved = (
        "TRACE enter 3\nINTERFACE 3 x CALLS y END_INTERFACE\nDEMAND 3  STORED END_DEMAND\nTRACE update 3\n"
        "TRACE enter 3\nINTERFACE 3 x CALLS y END_INTERFACE\nDEMAND 3  STORED END_DEMAND\nTRACE update 3\n"
        "KEY_COUNT 2\nKEY_COUNT 2\nTRACE enter 2\nTRACE update 2\nADMISSION_ROUND 0 2\n"
    )
    metrics = ri.summarize_review_35_trace(interleaved)
    assert metrics["pass3_before_keys"] == 2 and metrics["pass3_after_keys"] == 0, metrics
    assert metrics["final_two_key_pass"] == "2", metrics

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

    # Review 40 unpatched negative control distinguishes fixture drift from missing instrumentation.
    drift_status = ri.evaluate_r40_unpatched_negative_control(
        driver_res={"rc": 1, "timed_out": False, "stdout": "", "stderr": "in client_rows\nAssertionError: ('01', '')\n"},
        direct_res={"rc": 2, "timed_out": False, "stdout": "", "stderr": drift_err},
        expected_fn="client_rows",
        expected_direct_rc=2,
        expected_direct_markers=(r"numerical abduction failed",),
        absent_markers=(r"^NUMROWS$", r"^ENDROWS$"),
    )
    assert drift_status == "input_syntax_drift", drift_status

    patched_status = ri.evaluate_r40_unpatched_negative_control(
        driver_res={"rc": 1, "timed_out": False, "stdout": "", "stderr": "in client_rows\nAssertionError\n"},
        direct_res={"rc": 2, "timed_out": False, "stdout": "", "stderr": "NUMROWS\nENDROWS\nnumerical abduction failed\n"},
        expected_fn="client_rows",
        expected_direct_rc=2,
        expected_direct_markers=(r"numerical abduction failed",),
        absent_markers=(r"^NUMROWS$", r"^ENDROWS$"),
    )
    assert patched_status == "negative_control_failed", patched_status

    good_r40_neg = ri.evaluate_r40_unpatched_negative_control(
        driver_res={"rc": 1, "timed_out": False, "stdout": "", "stderr": "in client_rows\nAssertionError: ('01', '')\n"},
        direct_res={"rc": 2, "timed_out": False, "stdout": "", "stderr": "No answer in num: numerical abduction failed\n"},
        expected_fn="client_rows",
        expected_direct_rc=2,
        expected_direct_markers=(r"numerical abduction failed",),
        absent_markers=(r"^NUMROWS$", r"^ENDROWS$"),
    )
    assert good_r40_neg == "negative_control_passed", good_r40_neg

    # Review 35 budget sweep validator catches identical budget-2 traces, pass-3 after keys,
    # licensed proposals, true jumps, and 40 vs 10000 diffs.
    b2_good = {
        "status": "reproduced",
        "key_counts": ["0", "2", "2"],
        "admission_rounds": ["0 1", "0 2"],
        "jumps_true": 0,
        "trace_events": 50,
        "pass3_before_keys": 0,
        "pass3_after_keys": 0,
        "final_two_key_pass": "2",
    }
    b40_good = {
        **b2_good,
        "trace_events": 54,
        "pass3_before_keys": 2,
    }
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": b2_good, "40": b40_good, "10000": b40_good},
        diff_2_40_lines=81,
        diff_40_10000_lines=0,
    ) == "reproduced"
    # Negative test: accidentally passing budget 2 three times (identical traces) must fail!
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": b2_good, "40": b2_good, "10000": b2_good},
        diff_2_40_lines=0,
        diff_40_10000_lines=0,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": b2_good, "40": {**b40_good, "pass3_after_keys": 1}, "10000": b40_good},
        diff_2_40_lines=81,
        diff_40_10000_lines=0,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": b2_good, "40": b40_good, "10000": b40_good},
        diff_2_40_lines=81,
        diff_40_10000_lines=1,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": b2_good, "40": {**b40_good, "admission_rounds": ["1 1", "0 2"]}, "10000": b40_good},
        diff_2_40_lines=81,
        diff_40_10000_lines=0,
    ) == "changed_result"
    assert ri.evaluate_review_35_sweep_entry(
        is_traced=True,
        per_budget={"2": {**b2_good, "jumps_true": 1}, "40": b40_good, "10000": b40_good},
        diff_2_40_lines=81,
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


def test_inner_timeout_preserved():
    """An inner subprocess.TimeoutExpired before the outer cap must classify as timeout."""
    with TemporaryDirectory() as tmp:
        inner_script = (
            "import subprocess, sys\n"
            "subprocess.run([sys.executable, '-c', 'import time; time.sleep(5)'], timeout=0.2, check=True)\n"
        )
        res = ri.run_bounded([sys.executable, "-c", inner_script], cwd=Path(tmp), timeout=10)
        assert not res["timed_out"] and res["rc"] != 0
        combined = res["stdout"] + res["stderr"]
        info = ri.extract_inner_timeout(combined)
        assert info is not None and abs(info["timeout_seconds"] - 0.2) < 1e-6, (info, combined)
        assert ri.classify_run_outcome(rc=res["rc"], timed_out=res["timed_out"], output=combined, expected_rc=0) == "timeout"


def test_separate_session_descendant_killed_on_timeout():
    """A child that spawns a separate-session grandchild (like replay-all.py) must be cleaned up.

    Redirect grandchild stdio to DEVNULL so proc.communicate() does not block
    waiting for a surviving grandchild's pipe EOF, and prove via a negative
    control that group-only killing leaves the grandchild alive.
    """
    import signal

    def run_spawn_case() -> tuple[dict, int]:
        with TemporaryDirectory() as tmp:
            pid_file = Path(tmp) / "grandchild.pid"
            script = (
                "import pathlib, subprocess, sys, time\n"
                "p = subprocess.Popen(\n"
                "    [sys.executable, '-c', 'import time; time.sleep(60)'],\n"
                "    start_new_session=True,\n"
                "    stdin=subprocess.DEVNULL,\n"
                "    stdout=subprocess.DEVNULL,\n"
                "    stderr=subprocess.DEVNULL,\n"
                ")\n"
                f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid), encoding='utf-8')\n"
                "time.sleep(60)\n"
            )
            res = ri.run_bounded([sys.executable, "-c", script], cwd=Path(tmp), timeout=1)
            assert res["timed_out"] and res["rc"] == 124
            assert pid_file.exists(), "Child did not write grandchild PID file before timeout"
            return res, int(pid_file.read_text(encoding="utf-8").strip())

    # Positive control: kill_process_tree terminates the separate-session grandchild promptly.
    grandchild_pid = None
    try:
        res, grandchild_pid = run_spawn_case()
        assert res["sec"] < 10, f"run_bounded blocked waiting on grandchild stdio ({res['sec']}s)"
        assert wait_until_stopped(grandchild_pid), f"Separate-session descendant {grandchild_pid} survived timeout"
    finally:
        if grandchild_pid is not None and is_pid_running(grandchild_pid):
            try:
                os.kill(grandchild_pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

    # Negative control: group-only cleanup leaves the separate-session grandchild running.
    saved_kill = ri.kill_process_tree
    neg_pid = None
    try:
        def group_only_kill(root_pid: int) -> None:
            try:
                os.killpg(root_pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

        ri.kill_process_tree = group_only_kill
        res, neg_pid = run_spawn_case()
        assert res["sec"] < 10, f"group-only control blocked on stdio ({res['sec']}s)"
        assert is_pid_running(neg_pid), "Expected group-only kill to leave separate-session grandchild alive"
    finally:
        ri.kill_process_tree = saved_kill
        if neg_pid is not None and is_pid_running(neg_pid):
            try:
                os.kill(neg_pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            wait_until_stopped(neg_pid)


def test_current_compiler_rejects_non_executable():
    """Current-compiler comparison refuses directories and non-executable files up front."""
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        non_exec = d / "fake_invargent"
        non_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        non_exec.chmod(0o644)

        for bad_path in (d, non_exec):
            try:
                ri.run_current_compiler_comparison(bad_path)
            except ValueError as exc:
                assert "not an executable file" in str(exc), exc
            else:
                raise AssertionError(f"run_current_compiler_comparison accepted {bad_path}")

            try:
                ri.main(["--current-compiler", str(bad_path)])
            except SystemExit as exc:
                assert exc.code == 2, exc
            else:
                raise AssertionError(f"main(--current-compiler) accepted {bad_path}")


def test_current_compiler_rejected_before_historical_staging():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        work = root / "work"
        non_exec = root / "fake_invargent"
        non_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        non_exec.chmod(0o644)
        args = ["--work-dir", str(work), "--run", "--review", "35",
                "--current-compiler", str(non_exec)]
        stderr = StringIO()
        with patch.object(ri, "stage_collab_dir",
                          side_effect=AssertionError("historical staging started")), redirect_stderr(stderr):
            try:
                ri.main(args)
            except SystemExit as exc:
                assert exc.code == 2, exc
            else:
                raise AssertionError("main accepted a non-executable current compiler")
        assert "not an executable file" in stderr.getvalue(), stderr.getvalue()
        assert not work.exists(), work


def test_build_failures_retained_without_crashing():
    """Missing or failed builds skip dependent legs cleanly and preserve the recorded cause."""
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        builds = work / "builds"
        builds.mkdir()
        stage = work / "stage"
        stage.mkdir()
        for fname in (
            "separated_result_keys.gadt",
            "interior_result_key.gadt",
            "punctured_key.gadt",
            "staged_result_keys.gadt",
            "tied_result_keys.gadt",
            "fixed_result_input.gadt",
        ):
            (stage / fname).write_text((HERE / fname).read_text(encoding="utf-8"), encoding="utf-8")

        failed_records = {
            "b56ec02-trace": {"name": "b56ec02-trace", "status": "timeout", "detail": "ocamlbuild timed out"},
            "ea0cf2c-control": {"name": "ea0cf2c-control", "status": "inapplicable_patch", "detail": "patch failed"},
        }
        sweep = ri.run_review_35_budget_sweep(builds, stage, timeout=5, build_records=failed_records)
        assert sweep["b56ec02-trace:plain"]["status"] == "timeout"
        assert sweep["b56ec02-trace:plain"]["skipped_due_to_build"] == "b56ec02-trace"
        assert sweep["b56ec02-control:plain"]["status"] == "build_failure"
        assert sweep["b56ec02-control:plain"]["skipped_due_to_build"] == "b56ec02-control"

        negs = ri.run_negative_controls(builds, stage, timeout=5, build_records=failed_records)
        by_name = {n["name"]: n for n in negs}
        assert by_name["r40_rows_unpatched"]["status"] == "inapplicable_patch"
        assert by_name["r40_rows_unpatched"]["skipped_due_to_build"] == "ea0cf2c-control"
        assert by_name["r34_trace_unpatched"]["status"] == "build_failure"

        # Verify main() writes --json and returns 1 when running against empty builds dir.
        out_json = work / "report.json"
        rc = ri.main(["--work-dir", str(work), "--run", "--review", "35", "--current-fixtures", "--json", str(out_json)])
        assert rc == 1
        saved = json.loads(out_json.read_text(encoding="utf-8"))
        assert saved["runs"][0]["status"] == "build_failure"
        assert saved["review_35_budgets"]["b56ec02-trace:plain"]["status"] == "build_failure"


def main():
    test_ocaml5_compat_rewriter()
    test_inventory_and_replay_all_registration()
    test_patch_applicability_and_isolation()
    test_guards_classification_and_verdicts()
    test_inner_timeout_preserved()
    test_separate_session_descendant_killed_on_timeout()
    test_current_compiler_rejects_non_executable()
    test_current_compiler_rejected_before_historical_staging()
    test_build_failures_retained_without_crashing()
    print(
        "Checked OCaml 5 compat rewriter, inventory, isolated patch checks, guards, "
        "verdicts, inner timeouts, separate-session cleanup, executable validation, "
        "and build-failure retention."
    )


if __name__ == "__main__":
    main()
