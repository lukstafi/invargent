#!/usr/bin/env python3
"""Controls for pairing completed runs, independent of the live corpus."""

from contextlib import redirect_stderr
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import regenerate as regen


def sample(directory, platform, *, revision="a" * 40, floor=None, verdict="yes",
           replay_hash=None, seconds=1, retries="liquid_bsearch,0\n"):
    directory.mkdir()
    meta = f"invargent: {revision}\ncompiler_sha256: {platform}\n"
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
    digest = replay_hash or regen.ev.file_sha256(results)
    (directory / "invariant_retries.csv").write_text(
        header + f"# results_sha256: {digest}\nprogram,invariant_retries\n" + retries,
        encoding="utf-8")
    repeat = directory / "1-liquid_bsearch/export_only.csv"
    repeat.parent.mkdir()
    repeat.write_bytes(results.read_bytes())
    hashes = {path: regen.ev.file_sha256(directory / path)
              for path in regen.files_for_comparison(True)}
    receipt = dict(platform=platform, measured_revision=revision, subset=True, sha256=hashes)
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
            path = args[0].split("/")[-1]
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

    def test_missing_timeout(self):
        with patch("shutil.which", return_value=None), patch.object(regen.ev, "toolchain") as tc:
            with self.assertRaisesRegex(ValueError, "timeout"):
                regen.check_versions()
            tc.assert_not_called()


if __name__ == "__main__":
    unittest.main()
