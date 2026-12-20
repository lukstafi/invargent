"""Run the JCA publishers with Pandoc in a private temporary checkout.

All fixture paths start absent. Only these tests and the builders create
directories and regular files there. No existing checkout is a destination.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class PublishTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.site = self.root / "site"
        self.jca = self.root / "jca"
        for directory in (self.site / "assets", self.site / "scripts",
                          self.jca / "agent-collab", self.jca / "scripts"):
            directory.mkdir(parents=True)
        (self.site / "assets/tufte.html5").write_text("$body$\n")
        (self.site / "assets/nav.html").write_text("")
        (self.jca / "Herbrand_JCA.md").write_text("Index content\n")
        for name in ("round-48-programs", "thesis-review-2"):
            (self.jca / "agent-collab" / (name + ".md")).write_text(name + " content\n")
        for script in ("build_agent_collab_html.sh", "build_jca_html.sh"):
            shutil.copyfile(Path(__file__).with_name(script), self.jca / "scripts" / script)

    def build(self, script, *args):
        return subprocess.run(
            ["bash", self.jca / "scripts" / script, *args], cwd=self.root,
            env=dict(os.environ, SITE_DIR=str(self.site)), capture_output=True,
            text=True, timeout=30,
        )

    def test_selection(self):
        (self.site / "scripts/og_meta.py").write_text("print('fixture')\n")
        page = self.jca / "agent-collab/round-48-programs.html"
        result = self.build("build_agent_collab_html.sh", "round-48-programs.md")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(list(self.jca.rglob("*.html")), [page])
        self.assertIn("round-48-programs content", page.read_text())
        result = self.build("build_jca_html.sh")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Index content", (self.jca / "Herbrand_JCA.html").read_text())

    def test_unmatched_after_valid(self):
        (self.site / "scripts/og_meta.py").write_text("print('fixture')\n")
        result = self.build("build_agent_collab_html.sh", "round-48-programs.md", "missing.md")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("no registered Markdown input matches 'missing.md'", result.stderr)
        self.assertEqual(list(self.jca.rglob("*.html")), [])

    def test_missing_metadata(self):
        for command in [("build_agent_collab_html.sh", "round-48-programs.md"),
                        ("build_jca_html.sh",)]:
            with self.subTest(script=command[0]):
                result = self.build(*command)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f"missing {self.site}/scripts/og_meta.py", result.stderr)
                self.assertEqual(list(self.jca.rglob("*.html")), [])


if __name__ == "__main__":
    unittest.main()
