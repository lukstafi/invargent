"""Spot accidental reference traversals in Lean 4.19 generated C."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.Front.check_ir import IR, check, read_module


if __name__ == "__main__":
    calls = {}
    for folder in ("PureRun", "BitPins", "DAG", "PurePin", "GroundPin"):
        for path in (IR / folder).glob("*.c"):
            read_module(path, calls)

    common = {
        "BitPins_Emit_Meter_blocksRun", "BitPins_Emit_Meter_fill",
        "PureRun_Meter_chunks", "PureRun_Meter_groupRun", "PureRun_Meter_heightsRun",
        "PureRun_Meter_itemRun", "PureRun_Meter_produce",
    }
    graph = {
        "PureRun_Shared_scan", "PureRun_Shared_tableRun", "PureRun_Shared_cellRun",
        "PureRun_Shared_link", "__private_JCA_PureRun_Vector_0__JCA_PureRun_Meter_loop",
    }
    explicit = {"PureRun_Flat_line", "PureRun_Flat_lines", "PureRun_Flat_write"}
    banned = {
        "PureRun_compile", "PureRun_Meter_cost", "PureRun_peak", "PureRun_heights",
        "PureRun_Shared_encode", "PureRun_Shared_cost", "PureRun_Shared_writeCost",
        "PureRun_Shared_table", "PureRun_Flat_encode", "PureRun_Flat_cost",
        "PureRun_Flat_preorder", "PureRun_Flat_writeCost", "PureRun_Flat_lineCost",
        "GroundPin_Alphabet_spine", "DAG_tableOf", "List_mapTR_loop", "List_ofFn",
        "List_flatMapTR_go", "List_appendTR", "List_replicateTR", "Array_ofFn_go",
    }
    check(calls, "PureRun_run", common, banned | graph | explicit, set())
    check(calls, "PureRun_Shared_run", common | graph, banned | explicit, set())
    check(calls, "PureRun_Flat_run", common | explicit, banned | graph, set())
