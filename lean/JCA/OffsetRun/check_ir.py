"""Spot extra traversals in the Lean 4.19 two-row compilers."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.BitRun.check_ir import direct_calls, required, words, banned
from JCA.Front.check_ir import IR, base, check, read_module
from JCA.LowerRun.check_ir import check_array


def exactly(calls, caller, callee, expected):
    name = "l_JCA_OffsetRun_" + caller
    count = sum(base(f) == "OffsetRun_" + callee for f, _, _ in calls[name])
    if count != expected:
        raise SystemExit(f"{caller} has {count} calls of {callee}, expected {expected}")


if __name__ == "__main__":
    check_array("OffsetRun/Render", "OffsetRun_buildPlan___rarg")
    check_array("OffsetRun/CoupledMeter", "OffsetRun_Coupled_buildRun___rarg")
    calls = direct_calls("OffsetRun", "Offsets", "GroupRun")
    common = words | {
        "LowerRun_Meter_normalize", "LowerRun_Meter_map", "OffsetRun_checksRun",
        "OffsetRun_sampleRun", "OffsetRun_emitLayer",
    }
    forbidden = banned | {
        "Offsets_grid", "Offsets_program", "Offsets_checks", "Offsets_sample",
        "OffsetRun_Coupled_glue", "OffsetRun_Curve_pad", "OffsetRun_compileMode",
        "OffsetRun_Coupled_compile", "OffsetRun_indexed", "OffsetRun_Primes_next",
        "OffsetRun_Short_modulus", "GroupRun_Loop_iterate", "Words_Normalize_emit",
        "GroupRun_Flat_page", "GroupRun_mass", "Monadic_flatten",
        "LowerRun_indices", "LowerRun_descend", "Words_spell", "List_replicateTR",
    }
    for variant in ("", "Short_", "Curve_", "Coupled_"):
        extra = set()
        if variant == "Coupled_":
            extra = {"OffsetRun_Coupled_glueRun", "OffsetRun_Primes_search"}
        if variant == "Curve_":
            extra = {"OffsetRun_Curve_padRun", "OffsetRun_Curve_shiftOnto"}
        check(calls, "OffsetRun_" + variant + "satExecute___rarg",
              common | extra, forbidden, set())
        check(calls, "OffsetRun_" + variant + "prefixExecute___rarg",
              common | required | extra, forbidden, set())
    writer = {"OffsetRun_Flat_write", "GroupRun_Flat_pageRun", "Front_flattenRun"}
    check(calls, "OffsetRun_Coupled_flatSAT___rarg", common | writer, forbidden, set())
    check(calls, "OffsetRun_Coupled_flatPrefix___rarg", common | required | writer, forbidden, set())
    exactly(calls, "Coupled_buildRun___rarg", "emitLayer", 4)
    exactly(calls, "Coupled_buildRun___rarg", "Coupled_glueRun", 1)
    exactly(calls, "Coupled_buildRun___rarg", "Coupled_plan", 1)
    exactly(calls, "Coupled_plan___elambda__1", "Primes_search", 1)
    exactly(calls, "renderPlan___rarg", "emitLayer", 4)

    # Follow the loop workers as well for the grid, where suspended
    # front-end specification closures no longer enter the call graph.
    grid = {}
    for folder in ("OffsetRun", "Offsets", "GroupRun", "LowerRun", "Words"):
        for path in (IR / folder).glob("*.c"):
            read_module(path, grid)
    check(grid, "OffsetRun_emitLayer___rarg",
          {"OffsetRun_emitCell", "OffsetRun_Key_value", "OffsetRun_powerRun"},
          forbidden | {"OffsetRun_Primes_search"}, set())
