"""Exercise the publication boundary without needing a Git checkout in Dune."""

import hashlib
import importlib.util
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import package_artifact as package
else:
    import package_artifact as package


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Artifact(unittest.TestCase):
    def setUp(self):
        results = b"# box: Lukaszs-MacBook-Pro\nprogram\np_results\n"
        entry_any = b"# box: Lukaszs-MacBook-Pro\nprogram\np_entry_any\n"
        floor = b"# box: Lukaszs-MacBook-Pro\nprogram\np_floor\n"
        ablation = b"# box: Lukaszs-MacBook-Pro\nprogram\np_ablation\n"
        cross_host = json.dumps({
            "table_sha256": {
                "results.csv": digest(results),
                "entry_any.csv": digest(entry_any),
                "floor_division.csv": digest(floor),
                "ablation.csv": digest(ablation),
            },
        }).encode("utf-8")
        self.files = {
            package.RESULTS: results,
            "bench/results/entry_any.csv": entry_any,
            "bench/results/floor_division.csv": floor,
            "bench/results/ablation.csv": ablation,
            package.RETRIES: f"# results_sha256: {digest(results)}\n".encode(),
            package.CROSS_HOST: cross_host,
        }

    def test_transitive_thesis_import(self):
        files = {
            "lean/lean-toolchain": b"",
            "doc/icfp27/artifact-lakefile.toml": b"",
            "lean/InvarGenT/Example.lean": b"import Std\nimport InvarGenT.GuardCut.Cut\n",
            "lean/InvarGenT/GuardCut/Cut.lean": "import «thesis-review-40»\n".encode(),
        }
        with patch.object(package, "PROOFS", ["Example"]), self.assertRaisesRegex(
                ValueError, "unsupported Lean import in InvarGenT/GuardCut/Cut.lean"):
            package.select_proofs(files)

    def test_planted_name(self):
        self.files["examples/p.gadt"] = b"(* reviewed by Lukasz Stafiniak *)"
        with self.assertRaisesRegex(ValueError, "anonymity check failed: examples/p.gadt"):
            package.anonymize(self.files)

    def test_member_name(self):
        self.files["src/LukStafi.ml"] = b""
        with self.assertRaisesRegex(ValueError, "anonymity check failed"):
            package.anonymize(self.files)

    def test_body(self):
        for text in ("Łukasz", "/Users/reviewer/project", "/home/me/",
                     "https://github.com/personal/repo", "foo\0bar"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "anonymity"):
                package.check_text("README.md", text.encode())
        package.check_text("README.md", b"https://github.com/Z3Prover/z3")

    def test_retry_link(self):
        files = package.anonymize(self.files)
        self.assertNotIn(b"Lukasz", files[package.RESULTS])
        self.assertIn(digest(files[package.RESULTS]).encode(), files[package.RETRIES])
        summary = json.loads(files[package.CROSS_HOST].decode("utf-8"))
        expected_digests = {
            name: digest(files[f"bench/results/{name}"])
            for name in package.CROSS_HOST_TABLES
        }
        self.assertEqual(len(set(expected_digests.values())), len(package.CROSS_HOST_TABLES))
        self.assertEqual(summary["table_sha256"], expected_digests)

    def test_stale_cross_host_link(self):
        self.files["bench/results/ablation.csv"] += b"q\n"
        with self.assertRaisesRegex(ValueError, "cross_host.json does not identify"):
            package.anonymize(self.files)

    def test_stale_retry_link(self):
        recorded = digest(self.files[package.RESULTS])
        self.files[package.RESULTS] += b"q\n"
        actual = digest(self.files[package.RESULTS])
        with self.assertRaisesRegex(ValueError, "does not identify") as error:
            package.anonymize(self.files)
        self.assertIn(f"recorded {recorded}", str(error.exception))
        self.assertIn(f"actual {actual}", str(error.exception))

    def test_search_faults_redaction_and_digest_rebind(self):
        ab_src = self.files[package.ABLATION]
        sf_base = b"# box: LukaszsacStudio.fritz.box\nprogram\np\n"
        sf_ab = (
            "# box: LukaszsacStudio.fritz.box\n"
            f"# ablation_sha256: {digest(ab_src)}\n"
            "program,strategy\n"
        ).encode()
        sf_res = (
            "# box: LukaszsacStudio.fritz.box\n"
            f"# baseline_sha256: {digest(sf_base)}\n"
            "fault,program\n"
        ).encode()
        sf_ann = (
            "# box: LukaszsacStudio.fritz.box\n"
            f"# results_sha256: {digest(sf_res)}\n"
            "fault,program\n"
        ).encode()
        files = {
            **self.files,
            package.SF_BASELINE: sf_base,
            package.SF_ABLATION: sf_ab,
            package.SF_RESULTS: sf_res,
            package.SF_ANNOTATED: sf_ann,
        }
        anon = package.anonymize(files)
        for path in (package.SF_BASELINE, package.SF_ABLATION, package.SF_RESULTS, package.SF_ANNOTATED):
            self.assertNotIn(b"Lukasz", anon[path])
            self.assertIn(b"box: mac-studio", anon[path])
        self.assertIn(
            f"# ablation_sha256: {digest(anon[package.ABLATION])}".encode(),
            anon[package.SF_ABLATION],
        )
        self.assertIn(
            f"# baseline_sha256: {digest(anon[package.SF_BASELINE])}".encode(),
            anon[package.SF_RESULTS],
        )
        self.assertIn(
            f"# results_sha256: {digest(anon[package.SF_RESULTS])}".encode(),
            anon[package.SF_ANNOTATED],
        )
        stale_base = dict(files)
        stale_base[package.SF_BASELINE] = sf_base + b"q\n"
        with self.assertRaisesRegex(ValueError, "results.csv does not identify"):
            package.anonymize(stale_base)
        stale_ab = dict(files)
        stale_ab[package.ABLATION] = ab_src + b"q,s,same\n"
        with self.assertRaisesRegex(ValueError, "ablation_other_type.csv does not identify"):
            package.anonymize(stale_ab)

    def test_measured_sources(self):
        revision = "a" * 40
        self.files["bench/results/toolchain.txt"] = f"invargent: {revision}\n".encode()
        self.files[package.RESULTS] = (
            f"# invargent: {revision}\n"
            "program,fixture_sha256,expected_type,reference_target,reference_sha256\n"
            f"p,{digest(b'input')},no,q.gadti.target,{digest(b'signature')}\n"
        ).encode()
        measured = {"examples/p.gadt": b"input", "examples/q.gadti.target": b"signature"}
        with patch.object(package, "snapshot", return_value=measured) as read:
            with tempfile.TemporaryDirectory() as root:
                package.add_compiler(Path(root), self.files)
            read.assert_called_once_with(revision, package.MEASURED)
            for name, why in (("p.gadt", "fixture"), ("q.gadti.target", "signature")):
                with patch.dict(measured, {"examples/" + name: b"changed"}), \
                        tempfile.TemporaryDirectory() as root, self.assertRaisesRegex(ValueError, why):
                    package.add_compiler(Path(root), self.files)

    def test_missing_reference(self):
        revision = "b" * 40
        self.files["bench/results/toolchain.txt"] = f"invargent: {revision}\n".encode()
        for verdict in ("yes", "no"):
            self.files[package.RESULTS] = (
                f"# invargent: {revision}\n"
                "program,fixture_sha256,expected_type,reference_target,reference_sha256\n"
                f"p,{digest(b'input')},{verdict},,\n"
            ).encode()
            with self.subTest(verdict=verdict), tempfile.TemporaryDirectory() as root, \
                    patch.object(package, "snapshot", return_value={"examples/p.gadt": b"input"}), \
                    self.assertRaisesRegex(ValueError, "missing reference target"):
                package.add_compiler(Path(root), self.files)

    def test_checker_drift(self):
        with tempfile.TemporaryDirectory() as root, \
                patch.object(package.subprocess, "check_output", return_value=b"new"), \
                self.assertRaisesRegex(ValueError, "checker-lines.tex differs"):
            package.verify(Path(root), {"doc/icfp27/checker-lines.tex": b"old"})

    def test_upstream_check_packaged(self):
        self.assertIn("bench/liquid", package.PUBLISHED)
        self.assertIn("bench/dsolve.tsv", package.PUBLISHED)
        script = package.ROOT / "bench/liquid/check_upstream.py"
        spec = importlib.util.spec_from_file_location("check_upstream", script)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.assertTrue(module.PINS)
        for rel in ("bench/liquid/check_upstream.py", "bench/liquid/README.md",
                    "doc/icfp27/artifact.md"):
            with self.subTest(path=rel):
                data = (package.ROOT / rel).read_bytes()
                package.check_text(rel, data)
        for rel in ("doc/icfp27/artifact.md", "bench/liquid/README.md"):
            text = (package.ROOT / rel).read_text(encoding="utf-8")
            unwrapped = re.sub(r"\s*\\\n\s*", " ", text)
            with self.subTest(readme=rel):
                self.assertIn("check_upstream.py", unwrapped)
                for repo, sha in module.PINS.items():
                    self.assertIn(
                        f"fetch --depth=1 https://github.com/ucsd-progsys/{repo}.git {sha}",
                        unwrapped,
                    )


if __name__ == "__main__":
    unittest.main()
