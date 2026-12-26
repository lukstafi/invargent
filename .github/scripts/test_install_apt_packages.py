#!/usr/bin/env python3
"""Offline tests for install-apt-packages.sh and the two scripts that call it.

The installer runs with a PATH of one directory. It holds stand-ins for
`sudo` and `mktemp` and links to the real `bash`, `cat` and `rm`, the only
other programs the installer runs, so a missing or unusable stand-in fails the
test instead of reaching the host's `sudo`. The `sudo` stand-in records each
command and exits with the next status of a plan. It runs nothing, so no
test reaches apt or the network. The tests run a copy of the installer that
reads a fixture in place of /etc/os-release.
"""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
INSTALLER = HERE / "install-apt-packages.sh"
PAPER = HERE / "install-paper-deps.sh"
SETUP_OCAML = HERE / "install-setup-ocaml-deps.sh"
SOURCE_OS_RELEASE = ". /etc/os-release\n"

SUDO = f"""#!{sys.executable}
import json, os, sys
argv = sys.argv[1:]
record = {{"argv": argv}}
for word in argv:
    if word.startswith("Dir::Etc::sourcelist="):
        with open(word.split("=", 1)[1], encoding="utf-8") as f:
            record["sourcelist"] = f.read()
with open(os.environ["STUB_LOG"], "a", encoding="utf-8") as f:
    f.write(json.dumps(record) + "\\n")
with open(os.environ["STUB_PLAN"], encoding="utf-8") as f:
    plan = f.read().split()
status = int(plan.pop(0)) if plan else 0
with open(os.environ["STUB_PLAN"], "w", encoding="utf-8") as f:
    f.write(" ".join(plan))
sys.exit(status)
"""

# The installer asks GNU mktemp for a suffix, which BSD mktemp lacks.
MKTEMP = f"""#!{sys.executable}
import os, sys, tempfile
suffix = next(a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--suffix="))
fd, path = tempfile.mkstemp(suffix=suffix, dir=os.environ["STUB_TMPDIR"])
os.close(fd)
print(path)
"""


def find_bash():
    """Return a bash that expands an empty array under `set -u`, or None."""
    bash = shutil.which("bash")
    if bash is None:
        return None
    probe = subprocess.run([bash, "-c", "echo ${BASH_VERSINFO[0]} ${BASH_VERSINFO[1]}"],
                           capture_output=True, text=True, check=True)
    major, minor = map(int, probe.stdout.split())
    return bash if (major, minor) >= (4, 4) else None


BASH = find_bash()
# Ubuntu runners have bash 5, so a skip there would hide a broken test.
if BASH is None and os.environ.get("GITHUB_ACTIONS") == "true":
    raise SystemExit("install-apt-packages.sh tests need bash 4.4 or later on the runner")


@unittest.skipIf(BASH is None, "the installer needs bash 4.4 or later")
class InstallAptPackages(unittest.TestCase):
    def run_installer(self, plan, codename="noble", caller=PAPER, args=("latexmk",)):
        """Run `caller`, which runs the installer, and return the process and its sudo calls."""
        work = Path(tempfile.mkdtemp(prefix="install-apt-packages-"))
        self.addCleanup(shutil.rmtree, work)
        bin_dir = work / "bin"
        bin_dir.mkdir()
        for name, text in (("sudo", SUDO), ("mktemp", MKTEMP)):
            (bin_dir / name).write_text(text, encoding="utf-8")
            (bin_dir / name).chmod(0o755)
        for name in ("cat", "rm"):
            (bin_dir / name).symlink_to(shutil.which(name))
        (bin_dir / "bash").symlink_to(BASH)
        os_release = work / "os-release"
        os_release.write_text(f"ID=ubuntu\nVERSION_CODENAME={codename}\n", encoding="utf-8")
        script = INSTALLER.read_text(encoding="utf-8")
        self.assertEqual(script.count(SOURCE_OS_RELEASE), 1)
        installer = work / INSTALLER.name
        installer.write_text(script.replace(SOURCE_OS_RELEASE, f". {shlex.quote(str(os_release))}\n"),
                             encoding="utf-8")
        installer.chmod(0o755)
        shutil.copy2(caller, work / caller.name)
        tmpdir = work / "tmp"
        tmpdir.mkdir()
        (work / "plan").write_text(" ".join(map(str, plan)), encoding="utf-8")
        env = dict(os.environ, PATH=str(bin_dir),
                   STUB_LOG=str(work / "log"), STUB_PLAN=str(work / "plan"),
                   STUB_TMPDIR=str(tmpdir))
        proc = subprocess.run([BASH, str(work / caller.name), *args], env=env,
                              capture_output=True, text=True, timeout=60)
        log = work / "log"
        calls = ([json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()]
                 if log.exists() else [])
        # The EXIT trap removes the archive source file on every path.
        self.assertEqual(list(tmpdir.iterdir()), [])
        return proc, calls

    @staticmethod
    def steps(calls):
        """Name each sudo call by its apt-get action, its time limit and its sources."""
        names = []
        for call in calls:
            argv = call["argv"]
            apt = argv.index("apt-get")
            action = next(w for w in argv[apt + 1:] if w in ("update", "install"))
            if action == "install":
                action = ("download" if "--download-only" in argv
                          else "install" if "--no-download" in argv else "?")
            limit = argv[3] if argv[0] == "timeout" else "-"
            archive = any(w.startswith("Dir::Etc::sourcelist=") for w in argv)
            names.append(f"{action} {limit} {'archive' if archive else 'runner'}")
        return names

    def assert_packages(self, call):
        self.assertEqual(call["argv"][-4:], ["ocaml-dune", "ocaml", "poppler-utils", "latexmk"])

    def test_runner_sources_install_without_retry(self):
        proc, calls = self.run_installer([])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(self.steps(calls),
                         ["update 60s runner", "download 120s runner", "install - runner"])
        self.assertEqual(calls[2]["argv"][:2], ["DEBIAN_FRONTEND=noninteractive", "apt-get"])
        self.assert_packages(calls[2])
        self.assertNotIn("::warning::", proc.stdout)

    def test_setup_ocaml_packages(self):
        proc, calls = self.run_installer([], caller=SETUP_OCAML, args=())
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(self.steps(calls),
                         ["update 60s runner", "download 120s runner", "install - runner"])
        for call in calls[1:]:
            self.assertEqual(call["argv"][-7:], [
                "bubblewrap", "musl-tools", "rsync", "darcs", "g++-multilib",
                "gcc-multilib", "mercurial"])

    def test_failed_update_retries_from_the_archive(self):
        proc, calls = self.run_installer([100])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(self.steps(calls), [
            "update 60s runner", "update 60s archive", "download 300s archive",
            "install - archive"])
        self.assertIn("::warning::Runner apt sources could not supply the packages.", proc.stdout)
        sourcelist = calls[1]["sourcelist"]
        self.assertIn("URIs: https://archive.ubuntu.com/ubuntu/\n", sourcelist)
        self.assertIn("Suites: noble noble-updates noble-security\n", sourcelist)
        # Every archive call also drops the runner's sources.list.d mirrors.
        for call in calls[1:]:
            self.assertIn("Dir::Etc::sourceparts=-", call["argv"])
            self.assertEqual(call["sourcelist"], sourcelist)
        self.assert_packages(calls[3])

    def test_timed_out_download_retries_from_the_archive(self):
        proc, calls = self.run_installer([0, 124])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(self.steps(calls), [
            "update 60s runner", "download 120s runner", "update 60s archive",
            "download 300s archive", "install - archive"])
        self.assertIn("::warning::", proc.stdout)

    def test_archive_failure_stops_before_install(self):
        proc, calls = self.run_installer([100, 0, 124])
        self.assertEqual(proc.returncode, 124, proc.stderr)
        self.assertEqual(self.steps(calls), [
            "update 60s runner", "update 60s archive", "download 300s archive"])

    def test_installation_failure_is_not_retried(self):
        proc, calls = self.run_installer([0, 0, 100])
        self.assertEqual(proc.returncode, 100, proc.stderr)
        self.assertEqual(self.steps(calls),
                         ["update 60s runner", "download 120s runner", "install - runner"])
        self.assertNotIn("::warning::", proc.stdout)

    def test_empty_codename_stops_the_retry(self):
        proc, calls = self.run_installer([100], codename="")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("VERSION_CODENAME: Missing Ubuntu release codename in /etc/os-release",
                      proc.stderr)
        self.assertEqual(self.steps(calls), ["update 60s runner"])


if __name__ == "__main__":
    unittest.main()
