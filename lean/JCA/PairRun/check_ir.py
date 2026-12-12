"""Check selected generated calls after building JCA.PairRun under Lean 4.19."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.Front.check_ir import IR, check, read_module
from JCA.LowerRun.check_ir import check_array


def check_lookup():
    # The letter emitter receives a reference function and a metered
    # lookup. Check that only the lookup (argument 8) runs on the letter.
    source = (IR / "PairRun" / "Gates.c").read_text()
    start = re.search(r"^LEAN_EXPORT .* l_JCA_PairRun_codeRun___rarg\(.*\) \{$", source, re.M)
    if not start:
        raise SystemExit("Missing letter emitter")
    body = source[start.end():].split("LEAN_EXPORT", 1)[0]
    if re.findall(r"lean_apply_\d+\((x_\d+),", body) != ["x_8"]:
        raise SystemExit("Inspect indirect calls in the letter emitter")


if __name__ == "__main__":
    check_array("PairRun/Render", "PairRun_buildRun___rarg")
    calls = {}
    for folder in ("PairRun", "PairWords", "GroupRun", "Groups", "LowerRun", "Words",
                   "Front", "GuardRun", "DAG"):
        for path in (IR / folder).glob("*.c"):
            read_module(path, calls)

    shared = {
        "LowerRun_Meter_normalize", "LowerRun_Meter_length", "PairRun_render",
        "PairRun_markersRun", "PairRun_push", "PairRun_pinRun", "PairRun_codeRun",
    }
    writer = {"GroupRun_Flat_pageRun", "Front_flattenRun"}
    listed = {"LowerRun_Meter_seek", "PairRun_Listed_lookup"}
    front = {"Front_prepareRun", "GuardRun_numberRun"}
    banned = {
        "Direct_size", "Direct_cells", "Colouring_size", "Colouring_written",
        "Monadic_flatten", "Words_applyWord", "Words_spell", "Words_Normalize_emit",
        "LowerRun_descend", "LowerRun_indices", "PairWords_compile", "PairWords_sample",
        "PairWords_tailWord", "PairWords_Code_letter", "PairRun_indexed", "PairRun_compile",
        "GroupRun_Loop_iterate", "GroupRun_mass", "GroupRun_Flat_page",
        "List_mapTR_loop", "List_flatMapTR_go", "List_replicateTR", "List_ofFn",
        "List_idxOf", "List_findIdx_go",
    }
    check(calls, "PairRun_numbered", shared, banned | {"List_appendTR"}, set())
    check(calls, "PairRun_Flat_run", shared | writer, banned | {"List_appendTR"}, set())
    check(calls, "PairRun_Listed_run", shared | listed, banned | {"List_appendTR"}, set())
    check(calls, "PairRun_Fixed_execute", shared | listed | front, banned, {"GuardRun_numberRun"})
    check(calls, "PairRun_Fixed_write", shared | writer | listed | front, banned,
          {"GuardRun_numberRun"})
    check_lookup()
