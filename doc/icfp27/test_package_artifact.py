"""Exercise the publication boundary without needing a Git checkout in Dune."""

import hashlib
from pathlib import Path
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
        results = b"# box: Lukaszs-MacBook-Pro\nprogram\np\n"
        self.files = {
            package.RESULTS: results,
            package.RETRIES: f"# results_sha256: {digest(results)}\n".encode(),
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

    def test_stale_retry_link(self):
        recorded = digest(self.files[package.RESULTS])
        self.files[package.RESULTS] += b"q\n"
        actual = digest(self.files[package.RESULTS])
        with self.assertRaisesRegex(ValueError, "does not identify") as error:
            package.anonymize(self.files)
        self.assertIn(f"recorded {recorded}", str(error.exception))
        self.assertIn(f"actual {actual}", str(error.exception))

    def test_search_faults_redaction_and_digest_rebind(self):
        ab_src = b"# box: Lukaszs-MacBook-Pro\nprogram,strategy,outcome\np,s,other type\n"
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
            package.ABLATION: ab_src,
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
        with self.assertRaisesRegex(ValueError, "does not identify"):
            package.anonymize(stale_base)
        stale_ab = dict(files)
        stale_ab[package.ABLATION] = ab_src + b"q,s,same\n"
        with self.assertRaisesRegex(ValueError, "does not identify"):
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


if __name__ == "__main__":
    unittest.main()
