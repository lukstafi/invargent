#!/usr/bin/env python3
"""Compare the wide hole sweeps of two commits, program by program.

    python3 -B tools/compare_hole_sweeps.py BASE NEW DIR SEED/COUNT... [--jobs N]
                                            [--judge new|base|each] [--reuse OLD]
                                            [--again] [--family NAME]... [--timeout SECONDS]
                                            [--merge COMMIT] [--drop-builds]

BASE and NEW are commits of this repository. The tool builds each from `git
archive`, so no uncommitted change can enter, and runs the wide sweeps of
`src/HoleFillTest.ml` on both for every SEED/COUNT. It prints both commits and
every program whose verdict differs. First come the disagreements that BASE
lacks, then the reports that were right in BASE and that NEW withholds. A
refused split that also calls a live arm dead is only among the former.

With `--merge COMMIT`, NEW is first merged with COMMIT, as when a branch is compared
as it would be on a master that has moved. No branch or checkout changes: the merge
is a commit of the local repository that no ref names. The same two commits always
give the same merge, so a later run can reuse its sweeps. A conflict is an error.

The test draws and judges the programs, so both builds get the one of NEW, or
of BASE with `--judge base`. A change to the judge then never looks like a
change to the reports. The test may not compile against the other commit's
compiler: a test of NEW that names a new error message by its constant does not
compile with BASE, which lacks the constant. `--judge base` then judges both,
but it exercises nothing that NEW changed in the test. If neither test compiles
with both, `--judge each` leaves each commit its own, and then a difference can
come from the judge.

A disagreement is one filling that a program's report wrongly admits or
excludes, a hole refused needlessly, or an exception that stopped the judge. The
rows are compared without the lists of known disagreements, so adding an entry
to a list hides nothing. When NEW draws a program that BASE does not, all its
disagreements are new.

With `--again`, a second pass tries more fillings on each report that the first
one does not contradict. A report that they contradict is then a disagreement,
and no longer counts as a right one that NEW withholds. The tool prints how many
reports the second pass judged on each side. It takes several times as long as
the first pass. The judge must know `INVARGENT_HOLE_SWEEP_AGAIN`.

The second pass has a time limit for each program and one for each family. A
program that reaches a limit is undecided on that side: more fillings could
contradict its report. The tool lists each such program with the sides, and
counts them in its last line. A filling of the second pass that contradicts only
the report of NEW is unconfirmed when BASE is undecided, since BASE may not have
tried it. It is printed, but it is no disagreement that BASE lacks.

Each family of a sweep runs in a process of its own, N at a time. With two workers
or more, the two sides of a family start together, so that a busy box slows both.
A family stops at its time limit, which is ten minutes and half a minute for each
program of COUNT unless `--timeout` sets it.

A family that does not finish on one side is not compared, and it counts as no
agreement. The other families are. The tool then says for each such family which
side stopped and why, and prints the command that runs only the missing ones and
takes the rest from this DIR. Its last line names them, and it exits 4 unless a
finished family already shows a new disagreement.

A finished family must have written its file of rows, and the two sides must share
a program. A file can be empty, because a sweep may judge none of the programs
that a family draws. The judge must know `INVARGENT_HOLE_SWEEP_DIR` (#1283), and
its test executable `-list-names`. The tool also stops when either compiler's
checker does not work, because the judge asks it before it blames a report. When
BASE or NEW is the commit checked out here, uncommitted changes stop the tool
too: the sweep would silently leave them out.

`--reuse OLD` takes from OLD, the DIR of an earlier run, each finished family for
which nothing that decides its verdicts has changed. The tool builds both commits
all the same, then compares what `inputs` lists: the commit, the files of its
judge, both executables, SEED/COUNT with the other settings, z3, and the box. If
anything differs, it sweeps all families again. So it does with a family whose rows
in OLD are not the ones that the sweep wrote. Hence all rows of a side come from the
same build, seed and count. For each sweep, the tool prints how many families it
took from OLD. When no record there has the same inputs, it names those that differ
from the record with the fewest differences.

`--family NAME`, which can be repeated, sweeps only the families of these names, on
both sides, even if OLD has them. The others come from OLD. Without a finished one
there, a family is not compared, and the tool exits as for a family that did not
finish. NAME is the full name that the tool prints, such as `HoleFill:#1207: wide
sweep of arms:arms with facts`.

A sweep has a record, which lists its finished families with the digests of their
rows. The tool replaces it whenever a family finishes, so an interrupted run leaves
its finished families to reuse and nothing of the others, and so does a run that is
still going. Two runs never write to one DIR, since each has to create its own. Two
that start together both sweep. Reused rows are copied into DIR, so OLD can be
deleted and DIR can be the next OLD. A DIR whose sweeps ran in one process each has
nothing to reuse.

With `--drop-builds`, the tool deletes both source trees, with their builds, at the
end of a comparison. It keeps them when it stops with exit code 2, or is interrupted
before it starts to delete them, since they can show why. It deletes nothing else, and `--reuse` needs neither tree.
A tree that it cannot delete is named on standard error, and the exit code stays.
The command for `tools/diff_hole_reports.py`, which needs the builds, is then not printed.

What it reads: the rows that `sweep_row` in `src/HoleFillTest.ml` writes. Each
line is a JSON object with exactly the fields `program`, `mark`, `verdict`,
`again`, `undecided` and `wrong`. Any other field, type or mark is an error, and so is a
program that occurs twice in a file. `again` says whether the second pass tried
every filling on the report, and `undecided` whether it reached a limit. A judge
from before that pass writes no `again`, so its rows count as not judged again,
and `--again` refuses them. A judge from before the limits writes no `undecided`,
and none of its rows are.

What it writes: DIR, which must not exist. Anything already at that path, a link
included, is an error. DIR keeps both source trees with their builds, unless
`--drop-builds` is given, the logs, the records, and the rows, which have the
verdict of every program. Choose a DIR
outside the checkout. The tool changes nothing in OLD.

It needs `dune` and `ocaml` from one switch and `z3` on `PATH`. Variables that
start with `INVARGENT_`, `OUNIT_` or `DUNE_` do not reach the builds and sweeps.
N is 2 by default. An odd N leaves one worker idle while both sides are swept.

Exit codes:
  0  every family is compared, and NEW has no disagreement that BASE lacks
  1  NEW has one
  2  usage error, or a build or sweep that shows nothing
  3  every family is compared, and NEW has none, but some programs are undecided
  4  the compared families show none, but some family is not compared
"""

import argparse
from collections import Counter
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time
import traceback

import diff_hole_reports
from diff_hole_reports import ToolError, printable

ROOT = Path(__file__).resolve().parent.parent
# The guard sweep is built on the hole sweep, so the two files go together.
JUDGE = ("src/HoleFillTest.ml", "src/GuardFillTest.ml")
# What selects the sweeps. The guard sweep, which has another variable, is among them.
SWEEPS = ("-only-name", "wide sweep")
SUITE = "HoleFill:"
# Why a family that `--family` does not name has no rows.
LEFT_OUT = "left out by --family"
# How one family runs. OUnit's sequential runner has no time limit of its own. Its
# cache and its log have one path for all the processes of a build.
ALONE = ("-runner", "sequential", "-no-cache-filename", "-no-output-file")
# Variables that change how an OCaml program, `ocamlc` or z3 runs.
RUNTIME = ("OCAML", "CAML", "LD_", "DYLD_")
MARKS = {"-": "no verdict", "=": "agree", "i": "incomplete", "?": "unsettled",
         "u": "undecided", "r": "refused", "!": "disagree"}


def git(*args):
    proc = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    if proc.returncode != 0:
        raise ToolError(f"git {args[0]}: {proc.stderr.strip() or proc.returncode}")
    return proc.stdout.strip()


def resolve(commit):
    return git("rev-parse", "--verify", "--quiet", "--end-of-options", commit + "^{commit}")


def environment(**more):
    kept = {name: value for name, value in os.environ.items()
            if not name.startswith(("INVARGENT_", "OUNIT_", "DUNE_"))}
    # The probe and the sweep run in other directories, and have to find the z3
    # that `machine` finds.
    path = os.pathsep.join(map(os.path.abspath, os.get_exec_path()))
    return {**kept, "PATH": path, **more}


def logged(command, log, **options):
    """The exit status of `command`, whose output goes to the new file `log`."""
    with open(log, "xb") as out:
        return subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out,
                              stderr=subprocess.STDOUT, **options).returncode


def kill(process):
    """Kill the group of `process`.

    On macOS, `killpg` can miss a child whose fork is under way (#1580). Its parent is
    no zombie before the fork is done, so once `killpg` finds only zombies, or nothing,
    no such child is left. The loop ends after about a second all the same, because a
    process that waits for a device can hold its signal for longer. On Linux a fork
    cannot overlap with the signal, and `killpg` finds zombies there, which might never
    go away."""
    try:
        os.killpg(process.pid, signal.SIGKILL)
        for _ in range(1000 if sys.platform == "darwin" else 0):
            time.sleep(0.001)
            os.killpg(process.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass  # It has ended. For a group of zombies, macOS gives the second error.


class Commands:
    """The commands that the threads of one run start. Each leads a process group.

    Once `stop` returns, none runs and none can start. A thread checks for the stop and
    registers its command under one lock, so it does not matter which threads the
    executor knows when a signal interrupts it. Outside this promise are a second Ctrl-C,
    or a signal that comes while an error already stops the run, a SIGKILL of the tool,
    and a process that leaves the group of its command."""

    def __init__(self):
        self.lock = threading.Lock()
        self.running = set()
        self.stopped = None  # The exception that stopped the run.

    def stop(self, cause):
        with self.lock:
            if self.stopped:
                return
            self.stopped = cause
            while self.running:
                kill(self.running.pop())

    def end(self, process):
        """Kill what is left of a command, unless `stop` did."""
        with self.lock:
            if process in self.running:
                self.running.remove(process)
                kill(process)

    def run(self, command, log, directory, timeout, **variables):
        """The exit status of `command`, whose output goes to the new file `log`, or
        None at the time limit. A stopped run raises what stopped it."""
        with open(log, "xb") as out, self.lock:
            if self.stopped:
                raise self.stopped
            process = subprocess.Popen(command, cwd=directory, env=environment(**variables),
                                       stdin=subprocess.DEVNULL, stdout=out,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            self.running.add(process)
        try:
            status = process.wait(timeout)
        except subprocess.TimeoutExpired:
            status = None
        if status is not None and status >= 0:
            with self.lock:
                self.running.discard(process)
            return status
        self.end(process)  # After a signal, what the command started can still run.
        process.wait()
        if self.stopped:
            raise self.stopped
        return status

    def in_parallel(self, jobs, function, items):
        """`function` of each of the `items`, in their order, from `jobs` threads. An
        exception stops the run."""
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            try:
                futures = [pool.submit(function, item) for item in items]
                return [future.result() for future in futures]
            except BaseException as exc:
                self.stop(exc)
                pool.shutdown(wait=False, cancel_futures=True)
                raise


# A signal to the tool does not reach the process groups of its commands, so the tool
# has to unwind and stop them. Another SIGTERM must not interrupt that.
def unwind_on_sigterm():
    def unwind(number, _):
        signal.signal(number, signal.SIG_IGN)
        sys.exit(128 + number)

    signal.signal(signal.SIGTERM, unwind)


def extract(commit, tree, *paths):
    archive = tree.with_suffix(".tar")
    git("archive", "--format=tar", f"--output={archive}", commit, *paths)
    subprocess.run(["tar", "-xf", str(archive), "-C", str(tree)], check=True)
    archive.unlink()


def build(commit, tree, *names, judge=None, checker=True):
    """Build the executables `names` of `commit` in the new directory `tree`,
    with the test of `judge` if that is given. With `checker`, the compiler's
    checker has to work."""
    tree.mkdir()
    extract(commit, tree)
    if judge not in (None, commit):
        extract(judge, tree, *JUDGE)
    log = tree.with_suffix(".build.log")
    if logged(["dune", "build", "--root", ".", *(f"./src/{name}.exe" for name in names)],
              log, cwd=tree, env=environment()) != 0:
        hint = "" if judge in (None, commit) else (
            f" with the judge of {judge}. If the judge names something that this commit lacks, "
            "try another --judge")
        raise ToolError(f"{commit} does not build{hint}; see {log}")
    if checker:
        diff_hole_reports.require_checker(commit, executable(tree, "Main"), 60, environment())


def executable(tree, name):
    return str(tree / "_build" / "default" / "src" / f"{name}.exe")


def read_rows(path, again=False):
    """The rows of one family, by program. With `again`, each must say whether
    the second pass judged it."""
    text = path.read_text(encoding="utf-8")
    if text and not text.endswith("\n"):
        raise ToolError(f"{path}: the last line is cut short")
    rows = {}
    for number, line in enumerate(text.split("\n")[:-1], 1):
        row = json.loads(line)
        if isinstance(row, dict) and not again:
            row.setdefault("again", False)
        if isinstance(row, dict):
            row.setdefault("undecided", False)
        if not (isinstance(row, dict)
                and row.keys() == {"program", "mark", "verdict", "again", "undecided", "wrong"}
                and isinstance(row["program"], str) and row["mark"] in list(MARKS)
                and isinstance(row["verdict"], str if row["mark"] != "-" else type(None))
                and isinstance(row["again"], bool) and isinstance(row["undecided"], bool)
                and (row["undecided"] or row["mark"] != "u")
                and isinstance(row["wrong"], list)
                and all(isinstance(item, str) for item in row["wrong"])
                and bool(row["wrong"]) == (row["mark"] == "!")):
            raise ToolError(f"{path}:{number}: not a row of a hole sweep, "
                            "or one of a judge without the second pass")
        if row["program"] in rows:
            raise ToolError(f"{path}:{number}: a second row for one program")
        rows[row["program"]] = row
    return rows


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def program(name, version_option):
    path = shutil.which(name, path=environment()["PATH"])
    if path is None:
        raise ToolError(f"{name} is not on PATH")
    version = subprocess.run([path, version_option], env=environment(), capture_output=True, text=True,
                             check=True).stdout
    return [os.path.realpath(path), digest(path), version]


def machine():
    """What decides a compiler's verdicts beside its executable and its input."""
    return {
        "runtime": {name: value for name, value in sorted(os.environ.items())
                    if name.startswith(RUNTIME)},
        "solver": program("z3", "--version"),
        "box": [platform.node(), platform.platform()],
    }


def inputs(commit, judge, tree, seed, again):
    """Everything that decides the verdicts of a sweep, as JSON holds it."""
    return {
        "commit": commit,
        "judge": [git("rev-parse", f"{judge}:{path}") for path in JUDGE],
        # These also depend on the compiler and the libraries of the switch.
        "executables": [digest(executable(tree, name)) for name in ("Main", "Tests")],
        "sweeps": [*SWEEPS, *ALONE],
        "settings": {"INVARGENT_HOLE_SWEEP": seed, "INVARGENT_CHECK_TIMEOUT_MS": "60000",
                     "INVARGENT_HOLE_SWEEP_AGAIN": "1" if again else ""},
        **machine(),
    }


def read_records(old):
    """The records in `old` with their paths. Those of a run that is still going change,
    so whatever is said of them has to come from one reading."""
    records = []
    for path in sorted(old.glob("*.sweep-*.json")):
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
            record["inputs"].items(), record["rows"].items()
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            continue  # A damaged record is as good as none.
        records.append((path, record))
    return records


def earlier(records, wanted):
    """The files of rows, by name, that the `records` with the inputs `wanted` list."""
    found = {}
    for path, record in records:
        if record["inputs"] != wanted:
            continue
        for name, recorded in record["rows"].items():
            try:
                data = (path.with_suffix("") / name).read_bytes()
            except OSError:
                continue
            if hashlib.sha256(data).hexdigest() == recorded:
                found.setdefault(name, data)
    return found


def flat(inputs, prefix=""):
    """The inputs by name, with those of a nested object apart."""
    found = {}
    for name, value in inputs.items():
        found.update(flat(value, f"{prefix}{name} ") if isinstance(value, dict)
                     else {prefix + name: value})
    return found


def differing_inputs(records, wanted):
    """Lines that say why none of the `records` serves for `wanted`: the inputs in
    which the nearest one differs."""
    wanted, nearest = flat(wanted), None
    for path, record in records:
        there = flat(record["inputs"])
        names = [name for name in sorted(there.keys() | wanted.keys())
                 if there.get(name) != wanted.get(name)]
        if nearest is None or len(names) < len(nearest[1]):
            nearest = path.name, names, there
    if nearest is None:
        return ["It has no record that can be read."]
    record, names, there = nearest
    if not names:
        return [f"{record} would serve, but it is damaged."]
    lines = [f"{record} is the nearest. It differs in:"]
    for name in names:
        values = [json.dumps(inputs[name], ensure_ascii=False) if name in inputs else "nothing"
                  for inputs in (there, wanted)]
        # Digests and the solver's version would only hide the name.
        detail = f": {values[0]} there, {values[1]} here" if max(map(len, values)) <= 70 else ""
        lines.append(f"  {name}{detail}")
    return lines


def file_name(family):
    """The name that `write_rows` in `src/HoleFillTest.ml` gives a family's file."""
    return re.sub(rb"[^A-Za-z0-9]", b"_", family.encode()).decode() + ".jsonl"


def list_families(commit, tree):
    """The full names of the families of the hole sweeps, in the suite's order."""
    proc = subprocess.run([executable(tree, "Tests"), *SWEEPS, "-list-names"], cwd=tree,
                          env=environment(), stdin=subprocess.DEVNULL, capture_output=True, text=True)
    names = [name for name in proc.stdout.splitlines() if name.startswith(SUITE)]
    if proc.returncode != 0 or not names:
        raise ToolError(f"the test of {commit} lists no families of hole sweeps: "
                        + (proc.stderr.strip() or f"exit status {proc.returncode}"))
    return names


class Sweep:
    """One sweep of one side: the rows of its finished families, and why each other
    family has none."""

    def __init__(self, side, commit, judge, tree, families, seed, args):
        self.side, self.commit, self.tree, self.families = side, commit, tree, families
        self.seed, self.again = seed, args.again
        self.timeout = args.timeout or family_seconds(seed)
        self.directory = tree.with_name(f"{tree.name}.sweep-{seed.replace('/', '-')}")
        self.directory.mkdir()
        self.logs = self.directory.with_name(self.directory.name + ".logs")
        self.logs.mkdir()
        self.inputs = inputs(commit, judge, tree, seed, args.again)
        self.lock = threading.Lock()
        self.rows, self.digests, self.missing = {}, {}, {}
        records = read_records(args.reuse) if args.reuse else []
        known = earlier(records, self.inputs)
        for family in families:
            data = known.get(file_name(family))
            if args.family and family in args.family or data is None:
                continue
            (self.directory / file_name(family)).write_bytes(data)
            self.finish(family)
        if args.reuse:
            print(f"The sweep {seed} of {commit}: {len(self.rows)} of {len(families)} families are "
                  f"reused from {args.reuse}")
            if not known:
                for line in differing_inputs(records, self.inputs):
                    print("  " + printable(line))
        self.wanted = []
        for family in families:
            if family not in self.rows:
                if args.family and family not in args.family:
                    self.missing[family] = LEFT_OUT
                else:
                    self.wanted.append(family)

    def finish(self, family):
        """Read the rows of a finished family, and add it to the record."""
        path = self.directory / file_name(family)
        if not path.exists():
            raise ToolError(f"{family} of {self.commit} writes no rows; "
                            "its judge may lack INVARGENT_HOLE_SWEEP_DIR (#1283)")
        rows, found = read_rows(path, self.again), digest(path)
        with self.lock:
            self.rows[family], self.digests[path.name] = rows, found
            # The renaming keeps a half-written record from ever having its final name.
            record = self.directory.with_name(self.directory.name + ".json")
            part = record.with_suffix(".part")
            part.write_text(json.dumps({"inputs": self.inputs, "rows": self.digests}, indent=1),
                            encoding="utf-8")
            part.rename(record)

    def run(self, family, commands):
        log = self.logs / (Path(file_name(family)).stem + ".log")
        status = commands.run([executable(self.tree, "Tests"), "-only-exact", family, *ALONE], log,
                              self.tree, self.timeout, INVARGENT_HOLE_SWEEP_DIR=str(self.directory),
                              **self.inputs["settings"])
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
        # 3 says that the only failures are disagreements.
        if status in (0, 3) and lines and lines[-1].startswith(
                f"Hole sweep {self.seed} is complete: all 1 families finished"):
            self.finish(family)
            return
        why = (f"passed its limit of {self.timeout:g} s" if status is None
               else f"stopped with status {status}")
        self.missing[family] = f"{why}; see {log}"
        print(f"NOT FINISHED in {self.side}: {family} {self.missing[family]}", flush=True)


def family_seconds(seed):
    """The time limit of a family. The slowest took 10 s for each program on a busy
    box, and the second pass can add six minutes."""
    return 600 + 30 * int(seed.split("/")[1])


def sweep_both(base, new, jobs):
    """Run what the two sweeps want. Return the rows of the families that both sides
    finished, for each side by family and program, and the other families with the
    reason of each side that lacks them."""
    names = list(dict.fromkeys(base.families + new.families))
    # The suite has its slowest families last. They start first, so that no worker
    # waits for one at the end.
    tasks = [(family, [sweep for sweep in (base, new) if family in sweep.wanted])
             for family in reversed(names)]
    sides = min(jobs, max(len(sweeps) for _, sweeps in tasks) or 1)
    commands = Commands()
    commands.in_parallel(jobs // sides, lambda task: commands.in_parallel(
        sides, lambda sweep: sweep.run(task[0], commands), task[1]), tasks)
    missing = {family: reasons for family in names
               if (reasons := {sweep.side: sweep.missing[family] for sweep in (base, new)
                               if family in sweep.missing})}
    # A family that only one side's judge has stays, with all its programs on that side.
    rows = [{(family, program): row for family, found in sweep.rows.items()
             if family not in missing for program, row in found.items()} for sweep in (base, new)]
    return rows, missing


def show(row):
    return "not drawn" if row is None else printable(row["verdict"] or MARKS["-"])


def withheld(before, after):
    """Whether a right report of `before` is missing from `after`."""
    return bool(before and after and before["mark"] in "=i"
                and (after["mark"] in "r-" or "refuses needlessly" in after["wrong"]))


def compare(base, new, partial=False):
    """Print the differences. Only the rows of a `partial` comparison can share no
    program: the families with the shared ones can be missing. Return the number of disagreements that `base`
    lacks, the number of its right reports that `new` withholds, and the number
    of programs that are undecided on either side."""
    both = base.keys() & new.keys()
    if not both and not partial:
        raise ToolError("the two sweeps share no program")
    print(f"{len(both)} programs on both sides, {len(base) - len(both)} only in the base, "
          f"{len(new) - len(both)} only in the new commit")
    for name, rows in (("base", base), ("new", new)):
        counts = Counter(row["mark"] for row in rows.values())
        print(f"  {name}: " + ", ".join(f"{counts[mark]} {MARKS[mark]}" for mark in MARKS)
              + f"; {sum(row['again'] for row in rows.values())} judged again")
    changed = []
    for key in sorted(base.keys() | new.keys()):
        before, after = base.get(key), new.get(key)
        known = before["wrong"] if before else []
        added = [item for item in (after["wrong"] if after else []) if item not in known]
        # The first pass has no limit, so BASE tried everything that it finds.
        unconfirmed = bool(before and after and before["undecided"]
                           and (after["again"] or after["undecided"]))
        # A changed generator can replace every program of a family, so one that
        # a side did not draw is shown only when it adds a disagreement.
        if added or (before and after and before["verdict"] != after["verdict"]):
            changed.append((key, before, after, [] if unconfirmed else added,
                            withheld(before, after), added if unconfirmed else []))
    changed.sort(key=lambda change: (not change[3], not change[4]))
    for key, before, after, added, lost, unconfirmed in changed:
        print(f"-- {key[0]}\n{printable(key[1])}")
        print(f"   base: {show(before)}\n   new:  {show(after)}")
        for item in added:
            print(f"   NEW DISAGREEMENT: {printable(item)}")
        for item in unconfirmed:
            print(f"   UNCONFIRMED, since the base is undecided: {printable(item)}")
        if lost:
            print("   WITHHELD: the base has a right report")
    undecided = 0
    for key in sorted(base.keys() | new.keys()):
        sides = [name for name, rows in (("base", base), ("new", new))
                 if key in rows and rows[key]["undecided"]]
        if sides:
            undecided += 1
            print(f"UNDECIDED in {' and '.join(sides)}: {key[0]}\n{printable(key[1])}")
    return (sum(len(change[3]) for change in changed), sum(change[4] for change in changed),
            undecided)


def merged(*parents):
    """The hash of a commit that merges the second of two commits, given by their
    hashes, into the first. No ref names it."""
    tree = subprocess.run(["git", "-C", str(ROOT), "merge-tree", "--write-tree", "--name-only",
                           "--no-messages", *parents], capture_output=True, text=True)
    if tree.returncode == 1:
        raise ToolError(f"{parents[1]} does not merge into {parents[0]}: conflicts in "
                        + ", ".join(tree.stdout.splitlines()[1:]))
    if tree.returncode != 0:
        raise ToolError(f"git merge-tree: {tree.stderr.strip() or tree.returncode}")
    # A fixed author and date give the same merge the same hash.
    who = {f"GIT_{role}_{field}": value for role in ("AUTHOR", "COMMITTER") for field, value in
           (("NAME", "compare"), ("EMAIL", "compare@example.invalid"), ("DATE", "@0 +0000"))}
    commit = subprocess.run(
        ["git", "-C", str(ROOT), "-c", "i18n.commitEncoding=UTF-8", "commit-tree", "--no-gpg-sign",
         tree.stdout.strip(), "-p", parents[0], "-p", parents[1],
         "-m", f"Merge {parents[1]} into {parents[0]}"],
        env={**os.environ, **who}, capture_output=True, text=True, check=True)
    return commit.stdout.strip()


def two_commits(base, new, merge=None):
    """The hashes of both commits, which it also prints. With `merge`, the second one
    is the merge of `new` with that commit."""
    # Another worktree can move a branch at any time, so each name is read once.
    names = [base, new] if merge is None else [base, new, merge]
    hashes = {name: resolve(name) for name in dict.fromkeys(names)}
    checked_out = resolve("HEAD") in hashes.values()
    commits = [hashes[base], hashes[new]]
    if merge is not None:
        commits[1] = merged(hashes[new], hashes[merge])
    if checked_out and git("status", "--porcelain", "--untracked-files=normal"):
        raise ToolError("the checkout has uncommitted changes, which the comparison would leave out")
    for name, commit in zip(("base", "new"), commits):
        print(f"{name}: {git('log', '-1', '--no-show-signature', '--format=%H %s', commit)}")
    print("Each side is built from an archive of its commit, without uncommitted changes.")
    if git("merge-base", *commits) != commits[0]:
        print("Note: the new commit does not contain the base.")
    return commits


def new_directory(args):
    """Create the directory of this run. Refuse a missing one to reuse."""
    if args.reuse and not args.reuse.is_dir():
        raise ToolError(f"no directory {args.reuse} to reuse")
    args.dir.mkdir()


def drop_builds(trees):
    """Delete the source trees that `build` made in the directory of this run. A
    failure must not change the exit status, which tells what the comparison found."""
    sys.stdout.flush()
    for tree in trees:
        try:
            shutil.rmtree(tree)
        except OSError as exc:
            print(f"cannot delete {tree}: {exc}", file=sys.stderr)


def tree_paths(directory, commits):
    return [directory / f"{name}-{commit[:12]}" for name, commit in zip(("base", "new"), commits)]


def run(args):
    commits = two_commits(args.base, args.new, args.merge)
    judges = {"new": commits[1:] * 2, "base": commits[:1] * 2, "each": commits}[args.judge]
    if judges[0] == judges[1]:
        print(f"Both are judged by {JUDGE[0]} of {judges[0]}.")
    else:
        print(f"Each is judged by its own {JUDGE[0]}, so a difference can come from the judge.")
    sys.stdout.flush()
    new_directory(args)
    trees = tree_paths(args.dir, commits)
    for commit, judge, tree in zip(commits, judges, trees):
        build(commit, tree, "Main", "Tests", judge=judge)
    families = [list_families(commit, tree) for commit, tree in zip(commits, trees)]
    unknown = [name for name in args.family if name not in families[0] + families[1]]
    if unknown:
        raise ToolError(f"no family {unknown[0]!r}. The names are:\n  "
                        + "\n  ".join(dict.fromkeys(families[0] + families[1])))
    totals, missing = [0, 0, 0], []
    for seed in dict.fromkeys(args.seeds):
        print(f"== sweep {seed}", flush=True)
        sweeps = [Sweep(*side, seed, args)
                  for side in zip(("base", "new"), commits, judges, trees, families)]
        rows, lacking = sweep_both(*sweeps, args.jobs)
        missing += [(seed, family, reasons) for family, reasons in lacking.items()]
        count = len(set(families[0] + families[1]))
        print(f"{count - len(lacking)} of {count} families are compared")
        totals = [total + found
                  for total, found in zip(totals, compare(*rows, partial=bool(lacking)))]
        sys.stdout.flush()
    print(f"The verdict of every program is in {args.dir}/*.sweep-*/*.jsonl")
    if not args.drop_builds:
        print("To compare the reports of these builds on the suite's programs:\n  " + shlex.join(
            ["python3", "-B", "tools/diff_hole_reports.py",
             *(executable(tree, "Main") for tree in trees), "--check"]))
    if missing:
        print_missing(args, commits, missing)
    new_wrong, new_withheld, undecided = totals
    print(f"{new_wrong} disagreements that the base lacks; "
          f"{new_withheld} right reports of the base withheld; "
          f"{undecided} programs undecided at the time limit")
    if missing:
        stopped, left_out = split_missing(missing)
        named = [f"{seed} {family} ({' and '.join(reasons)})" for seed, family, reasons in stopped]
        print(f"INCOMPLETE: {len(missing)} families are not compared: "
              + "; ".join(named + [f"{left_out} left out by --family"] * bool(left_out)))
    if args.drop_builds:
        drop_builds(trees)
    return 1 if new_wrong else 4 if missing else 3 if undecided else 0


def split_missing(missing):
    """The families that some side should have swept, and the number of the others."""
    stopped = [entry for entry in missing if set(entry[2].values()) != {LEFT_OUT}]
    return stopped, len(missing) - len(stopped)


def print_missing(args, commits, missing):
    """Say why each family is not compared, and how to sweep only these."""
    for seed, family, reasons in split_missing(missing)[0]:
        for side, reason in reasons.items():
            print(f"NOT COMPARED in {seed}: {family}: {side} {reason}")
    print("To sweep only the families that are not compared, and take the others from this run:\n  "
          + shlex.join(["python3", "-B", "tools/compare_hole_sweeps.py", *commits, "ANOTHER_DIR",
                        *dict.fromkeys(args.seeds), "--jobs", str(args.jobs), "--judge", args.judge,
                        *["--again"] * args.again, *["--drop-builds"] * args.drop_builds,
                        "--reuse", str(args.dir)]))


def seed_and_count(text):
    if not re.fullmatch(r"[0-9]+/[1-9][0-9]*", text):
        raise argparse.ArgumentTypeError(f"not SEED/COUNT with a positive COUNT: {text}")
    return text


def workers(text):
    if int(text) < 1:
        raise argparse.ArgumentTypeError(f"not a positive number of workers: {text}")
    return int(text)


def seconds(text):
    limit = float(text)
    if not 0 < limit < float("inf"):
        raise argparse.ArgumentTypeError(f"not a positive number of seconds: {text}")
    return limit


def add_shared_options(parser):
    """The options that the comparisons of generated programs and of exports have too."""
    parser.add_argument("--merge", metavar="COMMIT",
                        help="compare the merge of NEW and COMMIT, made here, instead of NEW")
    parser.add_argument("--drop-builds", action="store_true",
                        help="delete both source trees and their builds after the comparison")


def finish(name, run, args):
    """The exit status of `run`. Any error gives 2, since 1 says that NEW is worse."""
    try:
        return run(args)
    except Exception as exc:
        if not isinstance(exc, (OSError, ValueError, subprocess.CalledProcessError, ToolError)):
            traceback.print_exc()
        print(f"{name}: {exc}", file=sys.stderr)
        return 2


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("new")
    parser.add_argument("dir", type=lambda path: Path(os.path.abspath(path)))
    parser.add_argument("seeds", nargs="+", type=seed_and_count, metavar="SEED/COUNT")
    parser.add_argument("--jobs", type=workers, default=2, help="families to run at once")
    parser.add_argument("--again", action="store_true",
                        help="add the second pass, with more fillings")
    parser.add_argument("--reuse", type=lambda path: Path(os.path.abspath(path)), metavar="OLD",
                        help="the DIR of an earlier run, whose families are used where nothing changed")
    add_shared_options(parser)
    parser.add_argument("--family", action="append", default=[], metavar="NAME",
                        help="sweep only this family, by its full name (repeatable)")
    parser.add_argument("--timeout", type=seconds, metavar="SECONDS",
                        help="the limit for each family instead of one that grows with COUNT")
    parser.add_argument("--judge", choices=("new", "base", "each"), default="new",
                        help="the commit whose test judges both (each: its own)")
    return finish("compare_hole_sweeps", run, parser.parse_args(argv))


if __name__ == "__main__":
    unwind_on_sigterm()
    sys.exit(main())
