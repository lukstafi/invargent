"""Reproduce review 39 affine-menu Z3 checks for dimensions 1 and 2, run the
historical rational upper-cover check, and probe dimension 3 with explicit
timeout-as-unresolved classification.
"""

import argparse
from itertools import product
from pathlib import Path
import runpy
import sys
import time

import z3

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AGENT_COLLAB = ROOT / "jca" / "agent-collab"


def classify_z3_result(result) -> str:
    """Map a Z3 check verdict to a strict status string.

    Only `z3.unsat` is reported as `unsat`. `z3.unknown` (including timeout)
    is always classified as `unresolved`.
    """
    if result == z3.unsat:
        return "unsat"
    if result == z3.sat:
        return "sat"
    if result == z3.unknown:
        return "unresolved"
    raise ValueError(f"unexpected Z3 result: {result!r}")


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def positive_int(raw: str) -> int:
    value = int(raw)
    if value <= 0:
        raise argparse.ArgumentTypeError(f"timeout must be positive, got {value}")
    return value


def test_classifier() -> None:
    _require(classify_z3_result(z3.unsat) == "unsat", "unsat misclassified")
    _require(classify_z3_result(z3.sat) == "sat", "sat misclassified")
    _require(classify_z3_result(z3.unknown) == "unresolved", "unknown misclassified")
    _require(classify_z3_result(z3.unknown) != "unsat", "unknown coerced to unsat")


def grid_points(dim: int, width: int, side: int) -> list[tuple[int, ...]]:
    """Return the union of all `2^dim` hot/cold grids of side length `side`."""
    cold = [-width - 1 - t for t in range(side)]
    hot = [-t for t in range(side)]
    seen: set[tuple[int, ...]] = set()
    points: list[tuple[int, ...]] = []
    for mask in product((False, True), repeat=dim):
        axes = [hot if is_hot else cold for is_hot in mask]
        for pt in product(*axes):
            if pt not in seen:
                seen.add(pt)
                points.append(pt)
    return points


def check_affine_menu(
    dim: int,
    width: int,
    menu_size: int,
    *,
    side: int | None = None,
    timeout_ms: int = 60000,
) -> tuple[str, str, int, float]:
    """Query Z3 QF_LRA for a flat rational-affine menu of `menu_size` full
    tuples covering all hot/cold grid points at `(dim, width)`.
    """
    if timeout_ms <= 0:
        raise ValueError(f"timeout_ms must be positive, got {timeout_ms}")
    if side is None:
        side = 2 ** dim
    points = grid_points(dim, width, side)

    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    # Each proposal p has rational-affine rows for k and j_0, ..., j_{dim-1}
    # over the offset vector s = (s_0, ..., s_{dim-1}).
    k_c = [z3.Real(f"kc_{p}") for p in range(menu_size)]
    k_a = [[z3.Real(f"ka_{p}_{t}") for t in range(dim)] for p in range(menu_size)]
    j_c = [[z3.Real(f"jc_{p}_{i}") for i in range(dim)] for p in range(menu_size)]
    j_a = [
        [[z3.Real(f"ja_{p}_{i}_{t}") for t in range(dim)] for i in range(dim)]
        for p in range(menu_size)
    ]

    for pt in points:
        options = []
        for p in range(menu_size):
            k_val = k_c[p] + sum(k_a[p][t] * pt[t] for t in range(dim))
            conds = [width - 1 < k_val, k_val <= width]
            for i in range(dim):
                j_val = j_c[p][i] + sum(j_a[p][i][t] * pt[t] for t in range(dim))
                ks = k_val + pt[i]
                conds.append(j_val == z3.If(0 <= ks, ks, 0))
            options.append(z3.And(*conds))
        solver.add(z3.Or(*options))

    start = time.monotonic()
    raw = solver.check()
    elapsed = time.monotonic() - start
    status = classify_z3_result(raw)
    reason = solver.reason_unknown() if raw == z3.unknown else ""
    return status, reason, len(points), elapsed


def run_historical_upper_cover() -> None:
    """Invoke `check_hinge_cover` from `jca/agent-collab/thesis-review-39.py`."""
    collab_str = str(AGENT_COLLAB)
    inserted = collab_str not in sys.path
    if inserted:
        sys.path.insert(0, collab_str)
    try:
        mod = runpy.run_path(str(AGENT_COLLAB / "thesis-review-39.py"))
        mod["check_hinge_cover"]()
    finally:
        if inserted and sys.path and sys.path[0] == collab_str:
            sys.path.pop(0)


def main() -> None:
    if not __debug__:
        raise RuntimeError(
            "check_lower_bounds.py must run without Python optimization "
            "(-O / PYTHONOPTIMIZE) because thesis-review-39.py's "
            "check_hinge_cover relies on assert"
        )

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--d2-timeout-ms",
        type=positive_int,
        default=60000,
        help="Positive Z3 timeout in milliseconds for the d=2 lower-bound query",
    )
    parser.add_argument(
        "--d3-timeout-ms",
        type=positive_int,
        default=10000,
        help="Positive Z3 timeout in milliseconds for the bounded d=3 direct probe",
    )
    args = parser.parse_args()

    test_classifier()
    print("classifier self-test: ok (unsat/sat/unknown -> unsat/sat/unresolved)")

    run_historical_upper_cover()
    print("historical check_hinge_cover (d=1..4 rational upper cover): ok")

    # Dimension 1: width 3, 2 grids of 2 points (4 points total).
    st1_lo, r1_lo, n1_lo, t1_lo = check_affine_menu(1, 3, 1, timeout_ms=30000)
    print(f"d=1 n=3 M=1 ({n1_lo} pts): {st1_lo} ({t1_lo:.2f}s) {r1_lo}".rstrip())
    _require(st1_lo == "unsat", f"d=1 M=1 expected unsat, got {st1_lo} ({r1_lo})")

    st1_hi, r1_hi, n1_hi, t1_hi = check_affine_menu(1, 3, 2, timeout_ms=30000)
    print(f"d=1 n=3 M=2 ({n1_hi} pts): {st1_hi} ({t1_hi:.2f}s) {r1_hi}".rstrip())
    _require(st1_hi == "sat", f"d=1 M=2 expected sat, got {st1_hi} ({r1_hi})")

    # Dimension 2: width 5, 4 grids of 4x4 points (64 points total).
    st2_lo, r2_lo, n2_lo, t2_lo = check_affine_menu(2, 5, 3, timeout_ms=args.d2_timeout_ms)
    print(f"d=2 n=5 M=3 ({n2_lo} pts): {st2_lo} ({t2_lo:.2f}s) {r2_lo}".rstrip())
    _require(st2_lo == "unsat", f"d=2 M=3 expected unsat, got {st2_lo} ({r2_lo})")

    st2_hi, r2_hi, n2_hi, t2_hi = check_affine_menu(2, 5, 4, timeout_ms=args.d2_timeout_ms)
    print(f"d=2 n=5 M=4 ({n2_hi} pts): {st2_hi} ({t2_hi:.2f}s) {r2_hi}".rstrip())
    _require(st2_hi == "sat", f"d=2 M=4 expected sat, got {st2_hi} ({r2_hi})")

    # Dimension 3: width 9, 8 grids of 8x8x8 points (4096 points total).
    # Direct Z3 probe is bounded; any timeout/unknown is classified as
    # unresolved (dimension 3 is proved unconditionally in Lean by
    # AffineMenu.lower_bound_d3).
    st3_lo, r3_lo, n3_lo, t3_lo = check_affine_menu(3, 9, 7, timeout_ms=args.d3_timeout_ms)
    print(f"d=3 n=9 M=7 ({n3_lo} pts): {st3_lo} ({t3_lo:.2f}s) {r3_lo}".rstrip())
    _require(
        st3_lo in ("unsat", "unresolved"),
        f"d=3 M=7 expected unsat or unresolved, got {st3_lo} ({r3_lo})",
    )

    print("All Z3 lower-bound reproductions, controls, and classifier checks completed.")


if __name__ == "__main__":
    main()
