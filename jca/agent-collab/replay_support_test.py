"""Check report mode of replay_support.py on a stand-in compiler and driver.

The stand-in compiler accepts a program containing "good" and rejects any
other. The driver expects three programs to be accepted, the third through a
helper that raises, as the drivers' `compile_and_run` helpers do.
"""
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_support
import replay_test_support

COMPILER = """#!/usr/bin/env python3
import sys
if "--noisy" in sys.argv:
    print("stdout start " + "junk " * 100 + "stdout end")
    print("stderr end", file=sys.stderr)
with open(sys.argv[-1], encoding="utf-8") as f:
    text = f.read()
sys.exit(0 if "good" in text else 2)
"""

DRIVER_PREAMBLE = '''"""Stand-in driver."""
import replay_support
replay_support.guard(__name__, __file__, revision="{revision}", compiler="positional")
import subprocess
import sys
from pathlib import Path

exe, work = sys.argv[1], Path(sys.argv[2])
{before}

def compile_and_run(name, text):
    path = work / (name + ".gadt")
    path.write_text(text)
    result = subprocess.run([exe, "-inform", path])
    if result.returncode:
        raise RuntimeError(name + " rejected")
    return name
'''

DRIVER = DRIVER_PREAMBLE + '''

for name, text in (("first", "good"), ("second", "bad")):
    path = work / (name + ".gadt")
    path.write_text(text)
    assert subprocess.run([exe, path]).returncode == 0, name
signature = compile_and_run("third", "bad")
assert signature == "third"
print("driver finished")
'''

# Workers compile; the main thread checks their results, as reviews 36 and 37 do.
THREADED = '''"""Stand-in threaded driver."""
import replay_support
replay_support.guard(__name__, __file__, revision="{revision}", compiler="positional")
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess
import sys
from pathlib import Path

exe, work = sys.argv[1], Path(sys.argv[2])
{before}

def compile_one(name):
    path = work / (name + ".gadt")
    path.write_text(name)
    return name, subprocess.run([exe, path]).returncode

with ThreadPoolExecutor(2) as pool:
    for name, code in pool.map(compile_one, ["good_one", "bad_one", "good_two"]):
        status = "accepted" if code == 0 else "rejected"
        assert re.fullmatch("accepted", status).group(0) == "accepted"
print("threaded driver finished")
'''


# A nested returning helper catches a raising helper's failure inside `return`,
# binds the caller's variable to None, and leaves the next program's verdict
# intact, as review 14's `check` does.
NESTED_RETURN = DRIVER_PREAMBLE + '''
def main():
    with open(work / "probe.log", "w") as probe:
        def check(name, text):
            return compile_and_run(name, text)

        signature = check("first", FIRST_INPUT)
        check("second", "good")
        if signature is None:
            return
        probe.write("probed " + signature + "\\n")

main()
print("nested return finished")
'''


def replay(work, revision, before="", variable="0123456", compiler="compiler", template=DRIVER, env=None):
    driver = work / "driver.py"
    driver.write_text(template.format(revision=revision, before=before))
    child_env = dict(os.environ if env is None else env, PYTHONPATH=str(HERE))
    child_env.pop("JCA_COMPILER_REVISION", None)
    child_env.pop("JCA_SAVE_PROGRAMS", None)
    child_env.pop("JCA_CHECK_TIMEOUT_MS", None)
    child_env.pop("JCA_COMPILER_TIMEOUT_S", None)
    child_env.pop("JCA_COMPILER_TIMEOUT_APPLIED_S", None)
    if variable:
        child_env["JCA_COMPILER_REVISION"] = variable
    return replay_test_support.run_python(
        [driver, work / compiler, work],
        env=child_env,
        label="replay_support driver",
    )


def test_positive_timeout():
    for raw, seconds in (("1", "1"), ("7200", "7200"), ("2.0", "2"), ("0.5", "0.5")):
        assert str(replay_support.positive_timeout(raw)) == seconds, raw

    # The interpreter that runs this suite in CI has no z3. Review 41 imports it
    # and calls only `Reals` before it reads its options.
    z3 = "def Reals(names):\n    return names.split()\n"
    with TemporaryDirectory() as tmp:
        (Path(tmp) / "z3.py").write_text(z3, encoding="utf-8")
        env = dict(os.environ, PYTHONPATH=tmp)
        # A script that accepts the limit goes on to `--help` and exits 0.
        for script, option in (("replay-all.py", "--timeout"),
                               ("round-48-programs.py", "--timeout"),
                               ("thesis-review-41.py", "--case-timeout")):
            for bad in ("-1", "0", "-0.5", "nan", "inf", "soon"):
                res = replay_test_support.run_python(
                    [HERE / script, f"{option}={bad}", "--help"], env=env, label=script)
                where = (script, bad, res)
                assert res.returncode == 2 and res.stdout == "", where
                assert f"error: argument {option}: timeout must be " in res.stderr, where
            res = replay_test_support.run_python(
                [HERE / script, f"{option}=2", "--help"], env=env, label=script)
            assert res.returncode == 0 and res.stdout.startswith("usage: "), (script, res)


def main():
    test_positive_timeout()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        compiler = work / "compiler"
        compiler.write_text(COMPILER)
        compiler.chmod(0o755)

        report = replay(work, "abcdef0")
        assert report.returncode == 0, report.stdout + report.stderr
        lines = report.stdout.splitlines()
        assert "driver finished" in lines, report.stdout
        assert lines[-1].startswith("replay: driver.py: 3 programs, 2 with behaviour that differs "
                                    "from revision abcdef0"), lines[-1]
        statuses = [line.split()[0] for line in lines
                    if line.split() and line.split()[0] in ("same", "differs")]
        assert statuses == ["same", "differs", "differs"], report.stdout
        assert "RuntimeError: third rejected" in report.stdout, report.stdout
        assert re.search(r"then left unfinished: driver\.py:\d+: NameError", report.stdout), report.stdout
        assert lines[-1].endswith("; 1 statements left unfinished after a difference"), lines[-1]

        noisy = replay(work, "abcdef0", template=DRIVER + """
result = subprocess.run([exe, "--noisy", work / "second.gadt"],
                        text=True, capture_output=True)
assert result.returncode == 0, result
""")
        assert noisy.returncode == 0, noisy.stdout + noisy.stderr
        assert "CompletedProcess(returncode=2, stdout_tail=" in noisy.stdout, noisy.stdout
        assert "stdout end" in noisy.stdout and "stderr end" in noisy.stdout, noisy.stdout
        assert "stdout start" not in noisy.stdout, noisy.stdout

        # Against the revision the note names, the first changed expectation fails.
        for revision in ("0123456", "0123456789abcdef"):
            strict = replay(work, revision)
            assert strict.returncode == 1 and "AssertionError: second" in strict.stderr, strict.stderr
        # So it does with the variable unset.
        unset = replay(work, "abcdef0", variable=None)
        assert unset.returncode == 1 and "AssertionError: second" in unset.stderr, unset.stderr
        # A failure before any compiler run is the driver's own, in report mode too.
        early = replay(work, "abcdef0", before='assert False, "no compiler yet"')
        assert early.returncode == 1 and "no compiler yet" in early.stderr, early.stderr
        # Checks on the main thread of what workers compiled are listed under no program.
        threaded = replay(work, "abcdef0", template=THREADED)
        assert threaded.returncode == 0, threaded.stdout + threaded.stderr
        assert "threaded driver finished" in threaded.stdout, threaded.stdout
        assert "AttributeError" in threaded.stdout, threaded.stdout
        assert threaded.stdout.splitlines()[-1].startswith(
            "replay: driver.py: 3 programs, 0 with behaviour that differs from revision abcdef0"), threaded.stdout
        assert "; 1 differences under no program" in threaded.stdout, threaded.stdout
        # Programs a driver skips are named, with the reason, in the summary.
        skipping = replay(work, "abcdef0", template=DRIVER.replace(
            'print("driver finished")',
            'replay_support.skip(("fourth", "fifth"), "require legacy float mode")\n'
            'replay_support.skip(("sixth",), "requires legacy float mode")\n'
            'print("driver finished")'))
        assert skipping.returncode == 0, skipping.stdout + skipping.stderr
        skipping_lines = skipping.stdout.splitlines()
        assert "Skipped fourth and fifth (require legacy float mode)." in skipping_lines, skipping.stdout
        assert "Skipped sixth (requires legacy float mode)." in skipping_lines, skipping.stdout
        assert skipping_lines[-1].endswith(
            "; 3 programs skipped: fourth and fifth (require legacy float mode), "
            "sixth (requires legacy float mode)"), skipping_lines[-1]
        # A nested `return` catches a compiler failure inside the helper and
        # returns None, so the next program keeps its verdict intact.
        nested = replay(work, "abcdef0", before='FIRST_INPUT = "bad"', template=NESTED_RETURN)
        assert nested.returncode == 0, nested.stdout + nested.stderr
        nested_lines = nested.stdout.splitlines()
        assert "nested return finished" in nested_lines, nested.stdout
        nested_statuses = [line.split()[0] for line in nested_lines
                           if line.split() and line.split()[0] in ("same", "differs")]
        assert nested_statuses == ["differs", "same"], nested.stdout
        assert "RuntimeError: first rejected" in nested.stdout, nested.stdout
        assert "unfinished" not in nested.stdout, nested.stdout
        assert "UnboundLocalError" not in nested.stdout, nested.stdout
        assert nested_lines[-1].startswith(
            "replay: driver.py: 2 programs, 1 with behaviour that differs from revision abcdef0"), nested_lines[-1]
        assert (work / "probe.log").read_text() == "", (work / "probe.log").read_text()
        nested_ok = replay(work, "abcdef0", before='FIRST_INPUT = "good"', template=NESTED_RETURN)
        assert nested_ok.returncode == 0, nested_ok.stdout + nested_ok.stderr
        nested_ok_lines = nested_ok.stdout.splitlines()
        nested_ok_statuses = [line.split()[0] for line in nested_ok_lines
                              if line.split() and line.split()[0] in ("same", "differs")]
        assert nested_ok_statuses == ["same", "same"], nested_ok.stdout
        assert (work / "probe.log").read_text() == "probed first\n", (work / "probe.log").read_text()
        # A subprocess that cannot be launched fails the driver, even after a difference.
        missing = replay(work, "abcdef0", template=DRIVER.replace(
            'print("driver finished")', 'subprocess.run(["no-such-ocaml-here"])'))
        assert missing.returncode == 1 and "FileNotFoundError" in missing.stderr, missing.stdout + missing.stderr
        # A compiler that cannot be launched is not a difference.
        (work / "inert").write_text(COMPILER)
        inert = replay(work, "abcdef0", compiler="inert")
        assert inert.returncode == 1 and "PermissionError" in inert.stderr, inert.stdout + inert.stderr

        # Negative control: a child that leaks an open file exits 0, yet replay()
        # sets error::ResourceWarning itself and fails on the finalizer warning.
        clean_template = DRIVER_PREAMBLE + "\nwith open(__file__, encoding='utf-8'):\n    pass\n"
        leaking_template = DRIVER_PREAMBLE + "\nleaked = open(__file__, encoding='utf-8')\ndel leaked\n"
        custom_env = {k: v for k, v in os.environ.items() if k != "PYTHONWARNINGS"}
        custom_env_before = dict(custom_env)
        clean = replay(work, "abcdef0", template=clean_template, env=custom_env)
        assert clean.returncode == 0, clean.stdout + clean.stderr
        assert custom_env == custom_env_before, "replay() mutated caller env"
        for label, call_env in (
            ("default env", None),
            ("env without PYTHONWARNINGS", custom_env),
            (
                "env ignoring ResourceWarning",
                dict(custom_env, PYTHONWARNINGS="ignore::ResourceWarning"),
            ),
        ):
            try:
                replay(work, "abcdef0", template=leaking_template, env=call_env)
            except AssertionError as exc:
                assert replay_test_support.UNCLOSED_FILE_PREFIX in str(exc), (label, exc)
            else:
                raise AssertionError(f"replay() did not fail on a leaking child ({label})")

    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))

    found = ".".join(map(str, sys.version_info[:3]))
    replay_support.require_python("suite.py", sys.version_info[:2], "a feature")
    replay_support.require_python("suite.py", sys.version_info[:3], "a feature")
    try:
        replay_support.require_python("dir/suite.py", (99, 1), "a feature")
    except SystemExit as exc:
        assert exc.code == ("suite.py needs Python 99.1 or later for a feature. "
                            f"{sys.executable} is Python {found}."), exc.code
    else:
        raise AssertionError("require_python accepted an older interpreter")

    saved_check = os.environ.pop(replay_support.CHECK_TIMEOUT_VARIABLE, None)
    saved_cap = os.environ.pop(replay_support.COMPILER_TIMEOUT_VARIABLE, None)
    try:
        assert replay_support.compiler_timeout(None) is None
        assert replay_support.compiler_timeout(180) == 180
        os.environ[replay_support.CHECK_TIMEOUT_VARIABLE] = "60000"
        assert replay_support.compiler_timeout(180) == 360

        os.environ[replay_support.COMPILER_TIMEOUT_VARIABLE] = "2"
        assert replay_support.compiler_timeout(None) == 2.0
        assert replay_support.compiler_timeout(180) == 2.0
        assert replay_support.compiler_timeout(1) == 2.0
        assert replay_support.compiler_timeout(60, default_ms=10000) == 2.0
        # Idempotent when a driver calls compiler_timeout before subprocess.run wraps it again.
        assert replay_support.compiler_timeout(replay_support.compiler_timeout(60, default_ms=10000)) == 2.0

        os.environ.pop(replay_support.CHECK_TIMEOUT_VARIABLE, None)
        assert replay_support.compiler_timeout(180) == 2.0
        assert replay_support.compiler_timeout(1) == 1
        os.environ[replay_support.CHECK_TIMEOUT_VARIABLE] = "60000"

        os.environ[replay_support.COMPILER_TIMEOUT_VARIABLE] = "   "
        assert replay_support.compiler_timeout(180) == 360

        for bad in ("0", "-1", "nan", "inf", "-inf", "abc"):
            os.environ[replay_support.COMPILER_TIMEOUT_VARIABLE] = bad
            try:
                replay_support.compiler_timeout(180)
            except ValueError:
                pass
            else:
                raise AssertionError(f"expected ValueError for {bad!r}")
    finally:
        if saved_check is None:
            os.environ.pop(replay_support.CHECK_TIMEOUT_VARIABLE, None)
        else:
            os.environ[replay_support.CHECK_TIMEOUT_VARIABLE] = saved_check
        if saved_cap is None:
            os.environ.pop(replay_support.COMPILER_TIMEOUT_VARIABLE, None)
        else:
            os.environ[replay_support.COMPILER_TIMEOUT_VARIABLE] = saved_cap
    print("Report mode records three programs, two differing, and keeps strict failures strict.")


if __name__ == "__main__":
    main()
