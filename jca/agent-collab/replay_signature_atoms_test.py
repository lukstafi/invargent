"""Check the linear numeric atom grammar against modern and archived signatures."""

import replay_support
replay_support.require_python(__file__, (3, 10), "zip(strict=True)")
from pathlib import Path
import runpy

import z3

from replay_support import parse_printed_numeric_atoms


def prove_equal(actual, expected, atom):
    solver = z3.Solver()
    solver.add(actual != expected)
    assert solver.check() == z3.unsat, (atom, actual, expected)


def main():
    x, y, z = z3.Reals("x y z")
    cases = {
        "min (x, y) ≤ z": z3.Or(x <= z, y <= z),
        "z≤max (x, y)": z3.Or(z <= x, z <= y),
        "min (x + -y, (-1/2) x + 2 y)≤z + (3/4)": z3.Or(
            x - y <= z + z3.RealVal("3/4"),
            -x / 2 + 2 * y <= z + z3.RealVal("3/4"),
        ),
        "0=max (x, y)": 0 == z3.If(x >= y, x, y),
    }
    for atom, expected in cases.items():
        [actual] = parse_printed_numeric_atoms([atom], z3, z3.Real)
        prove_equal(actual, expected, atom)

    legacy_parser = runpy.run_path(str(Path(__file__).with_name("thesis-review-28.py")))[
        "numeric_constraints"
    ]
    legacy_atoms = [
        "min||max (x, y + -z)", "x=min (y, z)", "x=max (y, z)",
        "(-1/2) x + 2 y ≤ z", "x = y + -z",
    ]
    for actual, expected, atom in zip(
        parse_printed_numeric_atoms(legacy_atoms, z3, z3.Real),
        legacy_parser(legacy_atoms, z3, z3.Real),
        legacy_atoms,
        strict=True,
    ):
        prove_equal(actual, expected, atom)

    for atom in ("max (x, y) ≤ z", "min||max (x, y", "x*y ≤ z",
                 "z ≤ max (min (x, y), z)", "x ≤ y ∧ y ≤ z"):
        try:
            parse_printed_numeric_atoms([atom], z3, z3.Real)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted unsupported atom: {atom}")
    print("Modern and legacy printed numeric atoms agree with their arithmetic.")


if __name__ == "__main__":
    main()
