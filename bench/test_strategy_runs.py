"""Check what the paper reads off strategy_runs.py's two tables, and how the script reads a trace."""

from pathlib import Path
import unittest
from unittest import mock

import evaluate as ev
import strategy_runs


TABLES = Path(ev.ROOT) / "bench/results"


def table(name):
    header, columns, rows = ev.read_csv_with_header(TABLES / name, strict=True)
    return ev.parse_header_meta(header), columns, rows


class StrategyRuns(unittest.TestCase):
    def setUp(self):
        self.meta, _, results = table("results.csv")
        self.results = {row["program"]: row for row in results}

    def check_provenance(self, meta, checker=None):
        """Compare the header with that of results.csv, or its checker limit with `checker`."""
        for key in ("invargent", "profile", "ocaml"):
            self.assertEqual(meta[key], self.meta[key])
        self.assertEqual(ev.z3_version(meta["z3"]), ev.z3_version(self.meta["z3"]))
        inference, limit = self.meta["limits"].split(", ")[:2]
        self.assertEqual(meta["limits"].split(", ")[:2],
                         [inference.replace("per program", "per run"), checker or limit])

    def test_the_checker_makes_no_program_reach_the_three_unreached_strategies(self):
        meta, columns, rows = table("strategies_checked.csv")
        self.check_provenance(meta)
        self.assertEqual(tuple(columns), strategy_runs.CHECKED)
        self.assertEqual([row["program"] for row in rows], list(self.results))
        for row in rows:
            result = self.results[row["program"]]
            self.assertEqual((row["outcome"], row["fixture_sha256"], row["flags"].split()),
                             (result["invargent"], result["fixture_sha256"],
                              ev.winning_flags(result)))
        header, _, ablation = ev.read_csv_with_header(TABLES / "ablation.csv", strict=True)
        names = ev.recorded_strategies(header)
        unchecked = {name for row in ablation if row["strategy"] == "none"
                     for name in row["detail"].removeprefix("reached: ").split(",")}
        checked = {name for row in rows for name in row["reached"].split(",")}
        unreached = {"plain_lets", "unguarded_functions", "integer_parameters"}
        self.assertEqual(set(names) - unchecked, unreached)
        self.assertEqual(set(names) - checked, unreached)

    def test_the_retries_of_limit_result_keys_only_save_work(self):
        meta, columns, rows = table("strategy_limits.csv")
        self.check_provenance(meta, checker="no checker")
        self.assertEqual(tuple(columns), strategy_runs.LIMITS)
        cells = {(row["disabled"], row["options"]): row for row in rows}
        self.assertEqual(set(cells), {(disabled, options) for disabled in strategy_runs.RETRIES
                                      for options in strategy_runs.OPTIONS})
        result = self.results[strategy_runs.PROGRAM]
        for (disabled, options), row in cells.items():
            with self.subTest(disabled=disabled, options=options):
                self.assertEqual(row["fixture_sha256"], result["fixture_sha256"])
                if disabled and not options:
                    self.assertEqual(row["outcome"], "rejects")
                    self.assertIn("exhausted its work limit", row["detail"])
                    ratio = (int(row["median_failed_work"])
                             / int(cells["", ""]["median_failed_work"]))
                    self.assertEqual(round(ratio), 3)
                else:
                    self.assertEqual((row["outcome"], row["signature_sha256"]),
                                     ("accepts", result["signature_sha256"]))

    def test_the_work_of_an_attempt(self):
        trace = ("TRACE pass 1 pass_count=1 t=0.1s\n"
                 "TRACE solve failed pass=1 guard_work=10 t=0.1s\n"
                 "TRACE num_retry kind=unsplit-fallback used=1 limit=1 guard_work=12 t=0.1s\n"
                 "TRACE solve failed pass=1 guard_work=40 t=0.1s\n"
                 "TRACE solve converged pass=2 guard_work=45 t=0.1s\n")
        self.assertEqual(strategy_runs.failed_work(trace), (45, [10, 30]))
        retry = "TRACE solve retry=earlier_guard_schedule\n"
        self.assertEqual(strategy_runs.failed_work(retry + trace), (45, [10, 30]))
        for end in ("timeout pass=1 guard_work=50 t=0.1s", "failed guard_work=50 t=0.1s",
                    "failed-after-convergence pass=1 guard_work=50 t=0.1s"):
            with self.subTest(end=end), self.assertRaisesRegex(ValueError, "another end"):
                strategy_runs.failed_work(trace + "TRACE solve " + end + "\n")

    def test_a_run_at_the_time_limit_gives_no_row(self):
        row = {"program": strategy_runs.PROGRAM, "flags": "", "fixture_sha256": ""}
        trace = "TRACE solve failed pass=1 guard_work=10 t=0.1s\n"
        with mock.patch.object(strategy_runs, "execute",
                               return_value=("timeout", "", "", trace)):
            _, runs = strategy_runs.limits("invargent", None, None, [row], 180, None)
            _, run, cell = runs[0]
            with self.assertRaisesRegex(ValueError, "time limit"):
                run(cell)


if __name__ == "__main__":
    unittest.main()
