#!/usr/bin/env python3
"""Controls for regenerate.py. Only the test of its samples reads the live manifest."""

import argparse
from contextlib import redirect_stderr, redirect_stdout
import functools
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import pre_witness
import regenerate as regen


def sample(directory, platform, *, revision="a" * 40, floor=None, verdict="yes",
           replay_hash=None, seconds=1, retries="liquid_bsearch,0\n",
           trip=("liquid_bsearch", "verified"), trip_compiler=None, trip_verdict="accepts",
           subset=True, profile="profile: release\n"):
    directory.mkdir()
    meta = f"invargent: {revision}\ncompiler_sha256: {platform}\n{profile}"
    (directory / "toolchain.txt").write_text(meta, encoding="utf-8")
    for name in regen.TABLES:
        (directory / (name + ".md")).write_text(name, encoding="utf-8")
    header = "".join("# " + line for line in meta.splitlines(keepends=True))
    fields = "program,flags,fixture_sha256,"
    key = "liquid_bsearch,,abc,"
    results = directory / "results.csv"
    results.write_text(header + fields + "invargent,infer_time\n" + key +
                       f"accepts,{seconds}\n", encoding="utf-8")
    (directory / "entry_any.csv").write_text(
        header + fields + "entries_differ\n" + key + verdict + "\n", encoding="utf-8")
    (directory / "ablation.csv").write_text(
        header + "# ablation_flags: -no_check\n# strategies: one\n" + fields +
        "strategy,outcome,detail\n" + key + "none,accepts,reached: one\n", encoding="utf-8")
    (directory / "floor_division.csv").write_text(
        header.replace(revision, floor or revision) + fields + "variant,outcome,time\n" +
        key + "original,timeout,180\n" + key + "universal,accepts,0.5\n", encoding="utf-8")
    (directory / "round_trip.csv").write_text(
        header.replace(f"compiler_sha256: {platform}",
                       f"compiler_sha256: {trip_compiler or platform}")
        + "program,flags,fixture_sha256,invargent,round_trip,time\n"
        + f"{trip[0]},,abc,{trip_verdict},{trip[1]},{seconds}\n", encoding="utf-8")
    digest = replay_hash or regen.ev.file_sha256(results)
    (directory / "invariant_retries.csv").write_text(
        header + f"# results_sha256: {digest}\nprogram,invariant_retries\n" + retries,
        encoding="utf-8")
    for name, path in regen.repeats(subset):
        repeat = directory / path
        repeat.parent.mkdir()
        repeat.write_text(results.read_text(encoding="utf-8").replace("liquid_bsearch", name),
                          encoding="utf-8")
    hashes = {path: regen.ev.file_sha256(directory / path)
              for path in regen.files_for_comparison(subset)}
    receipt = dict(platform=platform, measured_revision=revision, subset=subset, sha256=hashes)
    (directory / "run.json").write_text(json.dumps(receipt), encoding="utf-8")


class Regeneration(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.mac, self.linux = root / "mac", root / "linux"
        sample(self.mac, "darwin")

    def test_pair(self):
        sample(self.linux, "linux", seconds=2)
        with redirect_stderr(io.StringIO()):
            result = regen.summarize(self.mac, self.linux)
        self.assertEqual(result["paired_rows"], 5)
        self.assertEqual(
            result["table_sha256"],
            {name + ".csv": regen.ev.file_sha256(self.mac / (name + ".csv"))
             for name in regen.TABLES},
        )
        self.assertEqual(result["linux_over_mac"]["results"]["median"], 2)
        self.assertEqual(result["linux_over_mac"]["floor_division"]["count"], 0)
        self.assertIsNone(result["publication_revision"])
        self.assertEqual(len(list(regen.repeats(False))), 9)

    def test_a_half_without_the_release_profile_is_refused(self):
        for name, profile, found in (("dev", "profile: dev\n", "'dev'"), ("old", "", "None")):
            with self.subTest(name=name):
                half = self.mac.with_name(name)
                sample(half, "darwin", profile=profile)
                with self.assertRaisesRegex(
                        ValueError, f"results.csv: expected a release build, found profile {found}"):
                    regen.load_run(half, "darwin")
        receipt = json.loads((self.mac / "run.json").read_text(encoding="utf-8"))
        for path in ("invariant_retries.csv", "round_trip.csv", "1-liquid_bsearch/export_only.csv"):
            with self.subTest(path=path):
                table = self.mac / path
                text = table.read_text(encoding="utf-8")
                table.write_text(text.replace("# profile: release\n", ""), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, f"{path}: expected a release build"):
                    regen.read_tables(self.mac, receipt)
                table.write_text(text, encoding="utf-8")

    def load_summary(self, summary):
        """Read a summary as gen_numbers.py does, with the counts of the Mac tables."""
        (self.mac / "cross_host.json").write_text(json.dumps(summary, allow_nan=False),
                                                  encoding="utf-8")
        rows = {name: regen.ev.read_csv_with_header(self.mac / (name + ".csv"))[2]
                for name in regen.TABLES}
        return regen.gen_numbers.load_cross_host(
            self.mac, "a" * 40, {name: len(table) for name, table in rows.items()},
            rows["results"], rows["floor_division"])

    def test_the_published_tables_of_both_hosts_agree(self):
        results = regen.ROOT / "bench/results"
        summary = json.loads((results / "cross_host.json").read_text(encoding="utf-8"))
        mac, linux = ({name: regen.compare.read_run(half / (name + ".csv"))
                       for name in regen.TABLES} for half in (results, results / "linux"))
        for name in regen.TABLES:
            with self.subTest(table=name):
                self.assertEqual({half[name][2]["invargent"] for half in (mac, linux)},
                                 {summary["measured_revision"]})
                self.assertEqual(len(mac[name][1]), summary["paired_by_table"][name])
                with redirect_stdout(io.StringIO()) as report:
                    changed = regen.compare.show_changes(mac[name], linux[name],
                                                         ablation=name == "ablation")
                self.assertFalse(changed, report.getvalue())
        for name, column, verdict in (("results", "infer_time", "invargent"),
                                      ("floor_division", "time", "outcome")):
            self.assertEqual(regen.timing(mac[name][1], linux[name][1], column, verdict),
                             summary["linux_over_mac"][name])

    def test_paper_reads_the_summary(self):
        for seconds, timed, median in ((1, "1", "2.00"), (0.25, "0", "--")):
            with self.subTest(seconds=seconds):
                self.mac = self.mac.with_name(f"mac-{timed}")
                self.linux = self.linux.with_name(f"linux-{timed}")
                sample(self.mac, "darwin", subset=False, seconds=seconds)
                sample(self.linux, "linux", subset=False, seconds=2 * seconds)
                with redirect_stderr(io.StringIO()):
                    summary = regen.summarize(self.mac, self.linux)
                macros = self.load_summary(summary)
                self.assertEqual(macros["CrossHostPairedRows"], "5")
                self.assertEqual(macros["CrossHostManifestTimed"], timed)
                self.assertEqual(macros["CrossHostManifestMedian"], median)
                for name in regen.TABLES:
                    for field, key, value, message in (
                            ("table_sha256", name + ".csv", "0" * 64,
                             rf"stale summary \({name}\.csv"),
                            ("paired_by_table", name, summary["paired_by_table"][name] + 1,
                             f"paired_by_table.{name} is")):
                        with self.subTest(field=field, key=key):
                            changed = {**summary, field: {**summary[field], key: value}}
                            with self.assertRaisesRegex(ValueError, message):
                                self.load_summary(changed)

    def test_checkout_alias(self):
        alias = self.mac.parent / "alias"
        alias.symlink_to(self.mac, target_is_directory=True)
        with patch.object(regen, "ROOT", alias):
            with self.assertRaisesRegex(ValueError, "outside the checkout"):
                regen.create_output(self.mac / "1-liquid_bsearch" / "scratch")
        with self.assertRaises(FileExistsError):
            regen.create_output(alias)

    def publication(self, changed=None):
        def snapshot(cmd, *args):
            if cmd == "rev-parse":
                return b"b" * 40
            path = args[0].split("bench/results/")[1]
            return (self.mac / path).read_bytes() + (b"\n" if path == changed else b"")

        return patch.object(regen, "git", snapshot)

    def test_publication(self):
        sample(self.linux, "linux")
        with self.publication(), redirect_stderr(io.StringIO()):
            result = regen.summarize(self.mac, self.linux, baseline="old", published="new")
        self.assertEqual(result["publication_revision"], "b" * 40)
        self.assertEqual(result["measured_revision"], "a" * 40)
        self.assertEqual(result["baseline_publication_revision"], "b" * 40)
        self.assertEqual(result["baseline_measured_revision"], "a" * 40)

    def test_publication_mismatch(self):
        sample(self.linux, "linux")

        for changed in regen.PUBLICATION:
            with self.subTest(changed=changed), self.publication(changed):
                with self.assertRaisesRegex(ValueError, f"{changed} differs from publication"):
                    regen.summarize(self.mac, self.linux, published="new")

    def test_floor_revision(self):
        sample(self.linux, "linux", floor="b" * 40)
        with self.assertRaisesRegex(ValueError, "floor_division.csv: revision differs"):
            regen.summarize(self.mac, self.linux)

    def test_stale_replay(self):
        sample(self.linux, "linux", replay_hash="stale")
        with self.assertRaisesRegex(ValueError, "invariant replay"):
            regen.summarize(self.mac, self.linux)

    def test_retry_disagreement(self):
        sample(self.linux, "linux", retries="liquid_bsearch,1\n")
        diagnostics = io.StringIO()
        with redirect_stderr(diagnostics):
            with self.assertRaisesRegex(ValueError, "cross-host differences in invariant_retries"):
                regen.summarize(self.mac, self.linux)
        self.assertIn("liquid_bsearch: Mac 0, Linux 1", diagnostics.getvalue())

    def test_retry_rows(self):
        for i, rows in enumerate(("", "other,0\n", "liquid_bsearch,0\n" * 2,
                                  "liquid_bsearch,-1\n", "liquid_bsearch,1,2\n")):
            with self.subTest(rows=rows):
                directory = self.linux.with_name(f"linux-{i}")
                sample(directory, "linux", retries=rows)
                with self.assertRaisesRegex(ValueError, "invariant_retries.csv:"):
                    regen.load_run(directory, "linux")

    def test_round_trip_disagreement(self):
        sample(self.linux, "linux", trip=("liquid_bsearch", "timeout"))
        diagnostics = io.StringIO()
        with redirect_stderr(diagnostics):
            with self.assertRaisesRegex(ValueError, "cross-host differences in round_trip"):
                regen.summarize(self.mac, self.linux)
        self.assertIn("round_trip ('verified' -> 'timeout')", diagnostics.getvalue())

    def test_acceptance_in_one_table_only_is_reported(self):
        for i, (verdict, reported) in enumerate((("accepts", False), ("timeout", True))):
            with self.subTest(verdict=verdict):
                directory = self.linux.with_name(f"linux-{i}")
                sample(directory, "linux", trip_verdict=verdict)
                diagnostics = io.StringIO()
                with redirect_stderr(diagnostics):
                    regen.load_run(directory, "linux")
                self.assertEqual("liquid_bsearch is accepted in only one of" in
                                 diagnostics.getvalue(), reported)

    def test_round_trip_rows(self):
        for i, (change, message) in enumerate((
                (dict(trip=("other", "verified")), "expected the programs of results.csv"),
                (dict(trip_compiler="stale"), "expected rows measured at"))):
            with self.subTest(change=change):
                directory = self.linux.with_name(f"linux-{i}")
                sample(directory, "linux", **change)
                with self.assertRaisesRegex(ValueError, f"round_trip.csv: {message}"):
                    regen.load_run(directory, "linux")

    def test_cross_host_revision(self):
        sample(self.linux, "linux", revision="b" * 40)
        with self.assertRaisesRegex(ValueError, "same revision"):
            regen.summarize(self.mac, self.linux)

    def test_changed_verdict(self):
        sample(self.linux, "linux", verdict="no")
        with redirect_stderr(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "cross-host differences in entry_any"):
                regen.summarize(self.mac, self.linux)

    def test_partial_copy(self):
        sample(self.linux, "linux")
        (self.linux / "ablation.csv").write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "changed since run"):
            regen.summarize(self.mac, self.linux)

    STUDY_FILES = (*regen.FAULT_FILES, *regen.MUTATION_FILES)

    def record_studies(self, directory):
        for study in ("search_faults", "mutation"):
            (directory / study).mkdir()
        receipt = json.loads((directory / "run.json").read_text(encoding="utf-8"))
        for path in self.STUDY_FILES:
            (directory / path).write_text(path, encoding="utf-8")
            receipt["sha256"][path] = regen.ev.file_sha256(directory / path)
        (directory / "run.json").write_text(json.dumps(receipt), encoding="utf-8")

    def test_study_files_are_verified_and_published(self):
        sample(self.linux, "linux")
        self.record_studies(self.mac)
        with self.publication(), redirect_stderr(io.StringIO()):
            regen.summarize(self.mac, self.linux, published="new")
        for changed in self.STUDY_FILES:
            with self.subTest(changed=changed), self.publication(changed):
                with self.assertRaisesRegex(ValueError, f"{changed} differs from publication"):
                    regen.summarize(self.mac, self.linux, published="new")
        for path in self.STUDY_FILES:
            with self.subTest(path=path):
                original = (self.mac / path).read_bytes()
                (self.mac / path).write_bytes(b"edited")
                with self.assertRaisesRegex(ValueError, f"{path}: changed since run"):
                    regen.load_run(self.mac, "darwin")
                (self.mac / path).write_bytes(original)

    def test_study_without_digests_is_refused(self):
        # The receipt before #1114 left out the mutation files the run had made.
        self.record_studies(self.mac)
        receipt = json.loads((self.mac / "run.json").read_text(encoding="utf-8"))
        for study, files in (("search_faults", regen.FAULT_FILES),
                             ("mutation", regen.MUTATION_FILES)):
            for dropped in (files, files[-1:]):
                with self.subTest(study=study, dropped=dropped):
                    sha256 = {path: digest for path, digest in receipt["sha256"].items()
                              if path not in dropped}
                    (self.mac / "run.json").write_text(json.dumps(receipt | {"sha256": sha256}),
                                                       encoding="utf-8")
                    with self.assertRaisesRegex(
                            ValueError, "run.json has no digest for " + ", ".join(dropped)):
                        regen.load_run(self.mac, "darwin")

    def test_missing_timeout(self):
        with patch("shutil.which", return_value=None), patch.object(regen.ev, "toolchain") as tc:
            with self.assertRaisesRegex(ValueError, "timeout"):
                regen.check_versions()
            tc.assert_not_called()


class SameZ3(unittest.TestCase):
    """A Mac and Linux print different version lines for the same z3."""

    MAC = "Z3 version 5.4.1 - 64 bit"
    LINUX = MAC + " - build hashcode 145c0c51570a357cc558ce898ce77573ba9d4fbf"
    OTHERS = ("Z3 version 5.4.2 - 64 bit", LINUX.replace("5.4.1", "5.4.2"),
              "Z3 version 5.4.1 - 32 bit", MAC + " - build hashcode 145c0c5", "not installed")

    class Passed(Exception):
        """The replay got past its version check."""

    def replay_invariants(self, z3, *, compiler="abc", ocaml="5.5.1", timeout=60000):
        with tempfile.TemporaryDirectory() as scratch:
            results = Path(scratch, "results.csv")
            limit = regen.ev.format_checker_limit(timeout)
            results.write_text(f"# invargent: {compiler}\n# ocaml: {ocaml}\n# z3: {z3}\n"
                               f"# limits: compiler 180 s, {limit}\nprogram,invargent\n",
                               encoding="utf-8")
            with patch.object(regen.invariant_replay, "git", side_effect=self.Passed), \
                 redirect_stderr(io.StringIO()):
                regen.invariant_replay.replay_results(Path(scratch), results, "abc")

    def replay_pre_witness(self, z3, *, compiler=pre_witness.REVISION, ocaml="5.5.1"):
        archived = f"invargent: {compiler}\nocaml: {ocaml}\nspacer: {z3}\n"
        with tempfile.TemporaryDirectory() as scratch, \
             patch.object(pre_witness, "git", return_value=archived.encode()), \
             patch.object(pre_witness, "build_replay", side_effect=self.Passed), \
             patch("sys.argv", ["pre_witness.py", "--out", scratch]), \
             redirect_stdout(io.StringIO()):
            pre_witness.main()

    def test_replays_accept_the_recorded_release_only(self):
        for replay, refusal in ((self.replay_invariants, "requires the recorded versions .*; Z3: "),
                                (self.replay_pre_witness, "requires the archived versions; Z3: ")):
            for recorded in (self.MAC, self.LINUX):
                for installed in (self.MAC, self.LINUX, *self.OTHERS):
                    def first_line(cmd):
                        return installed if cmd[0] == "z3" else "5.5.1"

                    expected = ((ValueError, refusal) if installed in self.OTHERS
                                else (self.Passed, ""))
                    with self.subTest(replay=replay.__name__, recorded=recorded,
                                      installed=installed), \
                         patch.object(regen.ev, "first_line", first_line), \
                         patch.object(pre_witness, "first_line", first_line), \
                         self.assertRaisesRegex(*expected):
                        replay(recorded)

    def test_replays_name_each_item_that_differs(self):
        def first_line(cmd):
            return self.LINUX if cmd[0] == "z3" else "5.5.1"

        recorded = "replay requires the recorded versions and checker limit; "
        archived = "replay requires the archived versions; "
        old_z3 = "Z3 version 5.4.0 - 64 bit"
        ocaml = "OCaml: recorded 5.5.0, found 5.5.1"
        z3 = f"Z3: recorded {old_z3}, found {self.MAC}"
        for replay, versions, message in (
                (self.replay_invariants, {"compiler": "def"},
                 recorded + "compiler: recorded def, found abc"),
                (self.replay_invariants, {"ocaml": "5.5.0"}, recorded + ocaml),
                (self.replay_invariants, {"z3": old_z3}, recorded + z3),
                (self.replay_invariants, {"timeout": 10000}, recorded + (
                    "checker limit: recorded compiler 180 s, checker -check_timeout 10000 (10 s), "
                    "found checker -check_timeout 60000 (60 s)")),
                (self.replay_invariants, {"ocaml": "5.5.0", "z3": old_z3},
                 recorded + ocaml + "; " + z3),
                (self.replay_pre_witness, {"compiler": "def"},
                 archived + f"compiler: recorded def, found {pre_witness.REVISION}"),
                (self.replay_pre_witness, {"ocaml": "5.5.0"}, archived + ocaml),
                (self.replay_pre_witness, {"z3": old_z3}, archived + z3)):
            with self.subTest(replay=replay.__name__, **versions), \
                 patch.object(regen.ev, "first_line", first_line), \
                 patch.object(pre_witness, "first_line", first_line), \
                 self.assertRaises(ValueError) as refused:
                replay(**({"z3": self.MAC} | versions))
            self.assertEqual(str(refused.exception), message)

    def test_paper_toolchain_accepts_its_release_only(self):
        for z3 in (self.MAC, self.LINUX, *self.OTHERS):
            lines = ["ocaml: 5.5.1", f"z3: {z3}", "eldarica: Eldarica v2.3", "golem: Golem 0.9.0"]
            with self.subTest(z3=z3), patch("shutil.which", return_value="timeout"), \
                 patch.object(regen.ev, "toolchain", return_value=lines):
                if z3 in self.OTHERS:
                    with self.assertRaisesRegex(ValueError, "expected the paper toolchain"):
                        regen.check_versions()
                else:
                    regen.check_versions()


class FaultStudy(unittest.TestCase):
    """The step's order and refusals, with doubles for the measurements."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.steps = []

    def double(self, name, text="", fail=None):
        def step(*args, **kwargs):
            self.steps.append(name)
            self.arguments = args
            if fail == name:
                raise ValueError(f"{name} failed")
            return text
        return step

    def study(self, *, fail=None, baseline="accepted", cli="accepted_same"):
        out = Path(tempfile.mkdtemp(dir=self.root))
        (out / "search_faults").mkdir()
        self.steps.clear()
        fields = "program,off_verdict,on_verdict"
        texts = {"run_baseline": f"{fields}\np,{baseline},\n",
                 "run_ablation_other_type": f"{fields},cli_verdict\np,accepted,accepted,{cli}\n",
                 "run_fault_batch": "faults\n", "retry_exports": "retry\n"}
        with patch.multiple(regen.search_faults, **{
                name: self.double(name, text, fail) for name, text in texts.items()}), \
             patch.object(regen.gen_numbers, "search_fault_counts",
                          self.double("search_fault_counts", fail=fail)):
            regen.run_fault_study(out, "a" * 40, out / "ablation.csv", ())
        self.assertEqual([(out / path).read_text(encoding="utf-8") for path in regen.FAULT_FILES],
                         [*texts.values(), regen.search_faults.MANIFEST.read_text(encoding="utf-8")])

    ORDER = ["run_baseline", "run_ablation_other_type", "run_fault_batch",
             "retry_exports", "search_fault_counts"]

    def test_order_and_failed_steps(self):
        self.study()
        self.assertEqual(self.steps, self.ORDER)
        for i, name in enumerate(self.ORDER):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, f"{name} failed"):
                    self.study(fail=name)
                self.assertEqual(self.steps, self.ORDER[:i + 1])

    def test_intact_tool_errors_stop_before_the_faults(self):
        for i, broken in enumerate((dict(baseline="tool_error"), dict(cli="tool_error"))):
            with self.subTest(broken=broken):
                with self.assertRaisesRegex(ValueError, "intact compiler failed on p"):
                    self.study(**broken)
                self.assertEqual(self.steps, self.ORDER[:i + 1])

    def recheck(self, crash):
        """Run the real recheck of one cell on a compiler that crashes in one run."""
        out = Path(tempfile.mkdtemp(dir=self.root))
        (out / "search_faults").mkdir()
        self.steps.clear()
        sf = regen.search_faults

        def compiler(cmd, timeout, cwd):
            run = "cli" if "-proposal_sig" not in cmd else (
                "variant" if set(sf.ev.ablation_variant_flags(["all"])) <= set(cmd) else "default")
            names = ["case.gadti", "case.ml"]
            if run != "cli":
                names += ["proposal.gadti", "proposal.ml"]
            for name in names:
                (cwd / name).write_text(f"val {run} : Int\n", encoding="utf-8")
            if run == crash:
                return 2, "Checker: z3 stopped responding\n", 0
            return 0, "Checker: 1 obligations, 1 solver queries, 0.010s\n", 0

        with patch.object(sf, "run_baseline",
                          self.double("run_baseline", "program,off_verdict,on_verdict\n")), \
             patch.object(sf, "select_ablation_other_type",
                          return_value=("0" * 64, [("p", "sprint", "all", "", "1" * 64, b"")])), \
             patch.object(sf, "run_fault_batch",
                          self.double("run_fault_batch", fail="run_fault_batch")), \
             patch.object(sf.ms, "run_export", return_value=["ok", "ok", "ok", ""]), \
             patch.object(sf.ev, "toolchain", return_value=[]), \
             patch.object(sf.ev, "file_sha256", return_value="0" * 64), \
             patch.object(sf.ev, "run", compiler):
            regen.run_fault_study(out, "a" * 40, out / "ablation.csv", ())

    def test_checker_crash_in_the_recheck_stops_before_the_faults(self):
        for crash, message in (("default", "ablation default run failed on p"),
                               ("variant", "intact compiler failed on p"),
                               ("cli", "intact compiler failed on p")):
            with self.subTest(crash=crash):
                with self.assertRaisesRegex(ValueError, message):
                    self.recheck(crash)
                self.assertEqual(self.steps, ["run_baseline"])
        with self.assertRaisesRegex(ValueError, "run_fault_batch failed"):
            self.recheck(None)

    def test_invariant_replay_runs_the_winning_search(self):
        replay = regen.invariant_replay
        source = self.root / "source"
        (source / "examples").mkdir(parents=True)
        (source / "examples/p.gadt").write_bytes(b"input")
        signature = "val p : Int"
        plain = dict(program="p", checker_verdict="accepted", flags="-prefer_guess",
                     fixture_sha256=regen.ev.file_sha256(source / "examples/p.gadt"),
                     signature_sha256=regen.ev.signature_sha256(regen.ev.normalize(signature)))
        commands = []

        def execute(cmd, cwd, **kwargs):
            commands.append(cmd)
            (cwd / "p.gadti").write_text(signature, encoding="utf-8")
            return subprocess.CompletedProcess(cmd, 0, b"Checker: p, with invariants:\n")

        args = argparse.Namespace(check_timeout=60000)
        with patch.object(replay.subprocess, "run", execute):
            # The published rows before #982 have no column for the winner.
            for case in ({}, {"flags": "-auto", "auto_settings": "-prefer_guess"},
                         {"flags": "-auto", "auto_settings": "initial"},
                         {"flags": "-auto", "auto_settings": ""}, {"flags": "-auto"}):
                scratch = Path(tempfile.mkdtemp(dir=self.root))
                run = functools.partial(replay.replay, "invargent", source, scratch,
                                        plain | case, args)
                with self.subTest(case=case):
                    if case and not case.get("auto_settings"):
                        with self.assertRaisesRegex(ValueError, "without recorded winning"):
                            run()
                    else:
                        self.assertEqual(run(), ("p", 1))
        self.assertEqual(len(commands), 3)
        self.assertEqual(commands[0], commands[1])
        self.assertIn("-prefer_guess", commands[0])
        self.assertNotIn("-prefer_guess", commands[2])
        self.assertFalse(any("-auto" in cmd for cmd in commands))

    def host(self, faults, *, subset=False, fail=None, mutation=False):
        """Run one half with every command recorded and none executed.

        A command joins self.steps as its list of words, among the names of the
        doubles. The commands are also returned on their own."""
        out = Path(tempfile.mkdtemp(dir=self.root)) / "half"
        self.steps.clear()

        def execute(cmd, **kwargs):
            self.steps.append([str(word).replace(str(out), "OUT") for word in cmd])

        with patch.multiple(regen, commit=lambda ref: "a" * 40,
                            check_checkout=lambda revision: None, check_versions=lambda: None,
                            read_tables=lambda *args: None,
                            run_fault_study=self.double("study", fail=fail),
                            run_study=self.double("mutation", fail=fail)), \
             patch.object(regen.subprocess, "run", execute), \
             patch.object(regen.invariant_replay, "replay_results", lambda *args: None), \
             patch.object(regen.ev, "file_sha256", lambda path: "0" * 64), \
             patch.object(regen.ev, "compiler_profile", lambda compiler: "release"), \
             patch.object(regen.ev, "check_auto_winners",
                          self.double("check_auto_winners", fail=fail)), \
             patch.object(regen.search_faults, "check_patches",
                          self.double("check_patches", fail=fail)), \
             redirect_stderr(io.StringIO()):
            try:
                regen.run(out, subset, mutation, faults)
            except ValueError as exc:
                receipt = str(exc)
            else:
                receipt = json.loads((out / "run.json").read_text(encoding="utf-8"))
        return out, [step for step in self.steps if isinstance(step, list)], receipt

    DEV = ["dune", "build", "--root", regen.ev.ROOT, "--build-dir", str(regen.ROOT / "_build")]
    RELEASE = ["dune", "build", "--profile", "release", "--root", regen.ev.ROOT,
               "--build-dir", regen.ev.MEASURED_BUILD_DIR, "src/Main.exe"]

    def test_default_run_is_unchanged(self):
        _, plain, receipt = self.host(False)
        self.assertEqual(self.steps, [*plain[:2], "check_auto_winners", *plain[2:]])
        self.assertEqual(plain[0], self.RELEASE)
        # read_tables would refuse the revision that --no-build records.
        self.assertFalse(any("--no-build" in cmd for cmd in plain))
        self.assertEqual(sum("--round-trip" in cmd for cmd in plain), 1)
        self.assertEqual(set(receipt["sha256"]), set(regen.files_for_comparison(False)))
        _, studied, receipt = self.host(True)
        self.assertEqual(self.steps, ["check_patches", *studied[:3], "check_auto_winners",
                                      *studied[3:5], "study", *studied[5:]])
        self.assertEqual(studied[4][-1], "--recheck")
        # The study's dev binaries never replace the release one the tables time.
        self.assertEqual(studied[:2], [self.RELEASE, [
            *self.DEV, "src/FaultProbe.exe", "src/Main.exe"]])
        self.assertEqual(studied[2:], plain[1:])
        self.assertEqual(set(receipt["sha256"]),
                         {*regen.files_for_comparison(False), *regen.FAULT_FILES})

    def test_mutation_files_enter_the_receipt(self):
        out, commands, receipt = self.host(False, mutation=True)
        self.assertEqual(self.steps, [*commands[:3], "check_auto_winners",
                                      *commands[3:5], "mutation", *commands[5:]])
        self.assertEqual(commands[:2], [self.RELEASE, [*self.DEV, "src/GuardProbe.exe"]])
        self.assertEqual(set(receipt["sha256"]),
                         {*regen.files_for_comparison(False), "mutation/plan.csv",
                          "mutation/results.csv", "mutation/annotated.csv"})

    def test_only_floor_division_gets_the_longer_limit(self):
        for subset in (False, True):
            _, commands, _ = self.host(True, subset=subset)
            limits = {}
            for cmd in commands:
                if "--infer-timeout" in cmd:
                    script = Path(next(word for word in cmd if word.endswith(".py"))).name
                    limits.setdefault(script, set()).add(cmd[cmd.index("--infer-timeout") + 1])
            with self.subTest(subset=subset):
                self.assertEqual(limits, {"evaluate.py": {"180"}, "floor_division.py": {"600"}})

    def test_refused_mutation_study_stops_before_the_long_steps(self):
        _, commands, _ = self.host(True, mutation=True)
        self.assertEqual(self.steps, ["check_patches", *commands[:3], "check_auto_winners",
                                      *commands[3:5], "mutation", "study", *commands[5:]])
        out, commands, error = self.host(True, mutation=True, fail="mutation")
        self.assertEqual(error, "mutation failed")
        self.assertFalse((out / "run.json").exists())
        self.assertEqual(self.steps, ["check_patches", *commands[:3], "check_auto_winners",
                                      *commands[3:], "mutation"])
        self.assertEqual(commands[-1][-1], "--recheck")

    def mutation_study(self, subset, fail=None):
        """Run the mutation step with doubles for the study and its two readers."""
        out = Path(tempfile.mkdtemp(dir=self.root))
        self.steps.clear()
        with patch.multiple(regen.mutation_study, make_plan=self.double("plan", "plan\n"),
                            run_study=self.double("run_study"),
                            report=self.double("report", fail=fail)), \
             patch.object(regen.gen_numbers, "mutation_counts",
                          self.double("mutation_counts", fail=fail)):
            regen.run_study(out, subset)
        self.assertTrue(all((out / path).is_file() for path in regen.MUTATION_FILES))

    def test_mutation_study_is_checked(self):
        measured = ["plan", "run_study", "run_study"]
        self.mutation_study(False)
        self.assertEqual(self.steps, [*measured, "report", "mutation_counts"])
        self.mutation_study(True)
        self.assertEqual(self.steps, [*measured, "report"])
        for name in ("report", "mutation_counts"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, f"{name} failed"):
                    self.mutation_study(False, fail=name)

    def test_failed_study_leaves_no_receipt(self):
        out, commands, error = self.host(True, fail="study")
        self.assertEqual(error, "study failed")
        self.assertFalse((out / "run.json").exists())
        self.assertEqual(self.steps[-2:], [commands[-1], "study"])
        self.assertEqual(commands[-1][-1], "--recheck")
        out, _, error = self.host(True, fail="check_patches")
        self.assertEqual(error, "check_patches failed")
        self.assertFalse(out.exists())
        self.assertEqual(self.steps, ["check_patches"])

    def test_changed_auto_winner_stops_before_the_ablation(self):
        out, commands, error = self.host(False, fail="check_auto_winners")
        self.assertEqual(error, "check_auto_winners failed")
        self.assertEqual(self.arguments, (out / "results.csv",))
        self.assertEqual(self.steps, [self.RELEASE, commands[1], "check_auto_winners"])
        self.assertNotIn("--ablation", commands[1])

    def test_subset_samples_fit_the_manifest(self):
        rows = {row[0]: row for row in regen.ev.load_programs()}
        winners = regen.ev.load_auto_settings()
        # A row that wins at the first attempt would hide a lost winner.
        self.assertTrue([name for name in regen.SAMPLE if "-auto" in rows[name][2].split()
                         and winners[name][1] != "initial"])
        self.assertLessEqual(set(regen.FLOOR_SAMPLE),
                             set(regen.SAMPLE) & set(regen.ev.dsolve_table()))
        self.assertEqual({rows[name][1] for name in regen.FLOOR_SAMPLE}, {"dsolve"})

    def test_subset_selects_programs_for_each_step(self):
        _, commands, _ = self.host(False, subset=True)
        steps = [cmd for cmd in commands[1:]
                 if "--recheck" not in cmd and "--export-only" not in cmd]
        self.assertEqual(len(steps), 5)
        for cmd in steps:
            floor = any(word.endswith("floor_division.py") for word in cmd)
            with self.subTest(cmd=cmd):
                self.assertEqual(tuple(word for word in cmd if word in regen.SAMPLE),
                                 regen.FLOOR_SAMPLE if floor else regen.SAMPLE)

    def test_subset_measures_its_own_ablation_sample(self):
        _, plain, _ = self.host(False, subset=True)
        out, studied, _ = self.host(True, subset=True)
        self.assertEqual(self.arguments, (out, "a" * 40, out / "search_faults/sample/ablation.csv",
                                          regen.FAULT_SAMPLE))
        extra = [cmd for cmd in studied[2:] if cmd not in plain]
        self.assertEqual(len(extra), 1)
        self.assertIn("OUT/search_faults/sample", extra[0])
        self.assertEqual(extra[0][-1], *regen.FAULT_SAMPLE)


if __name__ == "__main__":
    unittest.main()
