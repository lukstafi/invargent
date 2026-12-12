"""Spot unintended reference traversals after building JCA.GroupRun with Lean 4.19."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.Front.check_ir import IR, check, read_module
from JCA.LowerRun.check_ir import check_array


if __name__ == "__main__":
    check_array("GroupRun/Render", "GroupRun_buildRun___rarg")
    calls = {}
    for folder in ("GroupRun", "Groups", "LowerRun", "Words", "Front", "GuardRun", "DAG"):
        for path in (IR / folder).glob("*.c"):
            read_module(path, calls)

    shared = {
        "LowerRun_Meter_normalize", "LowerRun_Meter_length", "GroupRun_render",
        "GroupRun_writeTags", "GroupRun_push", "GroupRun_groupRun",
    }
    writer = {"GroupRun_Flat_pageRun", "Front_flattenRun"}
    front = {"Front_prepareRun", "GuardRun_numberRun"}
    banned = {
        "Direct_size", "Direct_cells", "Colouring_size", "Colouring_written",
        "Monadic_flatten", "Words_applyWord", "Words_Normalize_emit",
        "LowerRun_descend", "LowerRun_indices", "Groups_compile", "Groups_signal",
        "Groups_label", "Groups_tags", "GroupRun_Loop_iterate", "GroupRun_lift",
        "GroupRun_compile", "GroupRun_mass", "GroupRun_Flat_page",
        "List_mapTR_loop", "List_flatMapTR_go", "List_replicateTR", "List_ofFn",
    }
    # The front end appends singletons and measures its name pool.
    check(calls, "GroupRun_run", shared, banned | {"List_appendTR"}, set())
    check(calls, "GroupRun_Flat_run", shared | writer, banned | {"List_appendTR"}, set())
    check(calls, "GroupRun_Eliminate_execute", shared | front, banned, {"GuardRun_numberRun"})
    check(calls, "GroupRun_Flat_execute", shared | writer | front, banned, {"GuardRun_numberRun"})
