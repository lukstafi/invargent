"""Check direct calls in the Lean 4.19 implementation, including suffix comparisons."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.Front.check_ir import CALL, FUNCTION, IR, check
from JCA.LowerRun.check_ir import check_array


def direct_calls(*extra):
    # Delayed carries suspended specification closures. Allocating one need
    # not run its body. Check direct calls only and name the concrete roots.
    calls = {}
    for folder in ("BitRun", "Unary", "Words", "LowerRun", "DAG", "Front", "Direct", *extra):
        for path in (IR / folder).glob("*.c"):
            name = None
            for number, line in enumerate(path.read_text().splitlines(), 1):
                if match := FUNCTION.match(line):
                    name = match[1]
                    calls[name] = []
                elif line.startswith("static "):
                    name = None
                elif name and (match := CALL.search(line)):
                    calls[name].append((match[1], path.name, number))
    return calls


required = {
    "Front_prepareRun", "BitRun_Emit_measure", "BitRun_Emit_build", "BitRun_Emit_rows",
    "BitRun_Emit_word", "BitRun_Emit_clauses", "BitRun_Emit_links",
    "BitRun_number", "BitRun_lookup", "BitRun_nodeEq", "BitRun_wireEq",
}
words = {"BitRun_Word_compile", "BitRun_Word_find", "BitRun_Word_nameEq"}
banned = {
    "BitRun_wireWeight", "BitRun_weight", "BitRun_Emit_assemble",
    "Unary_CNF_emitWord", "Unary_Links_build", "Unary_Links_compile",
    "Direct_size", "Direct_sat", "Words_Normalize_symbols", "Words_number",
    "List_flatMapTR_go", "List_mapTR_loop", "List_range", "List_ofFn",
}


if __name__ == "__main__":
    calls = direct_calls()
    check_array("BitRun/Verifier", "BitRun_Check_correctSize")
    check(calls, "BitRun_run___rarg", required, banned, set())
    check(calls, "BitRun_singleExecute___rarg", required | words, banned, set())
    check(calls, "BitRun_verify___rarg", required | {"BitRun_Check_verify"}, banned, set())
