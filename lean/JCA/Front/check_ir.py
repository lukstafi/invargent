"""Spot regressions in Lean 4.19 generated C after building JCA.Front and JCA.DAG."""

from pathlib import Path
import re


IR = Path(__file__).resolve().parents[2] / ".lake/build/ir/JCA"
FUNCTION = re.compile(r"LEAN_EXPORT \S+ (l_\w+)\(.*\) \{")
CALL = re.compile(r"(?:= |return )(l_\w+)\(")
CLOSURE = re.compile(r"lean_alloc_closure\(.*?\((l_\w+)\)")


def read_module(path, calls):
    name = None
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if match := FUNCTION.match(line):
            name = match[1]
            calls[name] = []
        elif line.startswith("static "):
            name = None
        elif name and (match := CALL.search(line) or CLOSURE.search(line)):
            calls[name].append((match[1], path.name, number))


def base(name):
    return name.removeprefix("l_").removeprefix("JCA_").split("___")[0]


def check(calls, root, required, banned, lengths):
    pending = ["l_JCA_" + root]
    visited = set()
    errors = []
    while pending:
        name = pending.pop()
        if name in visited or name not in calls:
            continue
        visited.add(name)
        for target, file, line in calls[name]:
            pending.append(target)
            # A lambda lifted from a specialization can carry its parent's
            # name. Follow its body to see which functions it actually calls.
            if "___lambda" in target or "___elambda" in target:
                continue
            if base(target) in banned or (
                base(target) == "List_lengthTRAux" and base(name) not in lengths
            ):
                errors.append(f"{file}:{line} {base(name)} -> {base(target)}")
    missing = required - {base(name) for name in visited}
    if missing:
        errors.append(f"Expected generated functions {sorted(missing)}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"{root} checked {len(visited)} generated functions")


if __name__ == "__main__":
    calls = {}
    for folder in ("Front", "GuardRun", "DAG"):
        for path in (IR / folder).glob("*.c"):
            read_module(path, calls)
    check(
        calls,
        "Front_execute",
        {"Front_prepareRun", "GuardRun_part", "GuardRun_numberRun", "GuardRun_compareName"},
        {
            "Direct_size", "Direct_table", "Direct_clauses", "Direct_topology",
            "Monadic_flatten", "Colouring_size", "Words_guardSystem", "Words_number",
            "List_flatMapTR_go", "List_mapTR_loop", "List_ofFn",
        },
        {"GuardRun_numberRun"},
    )
    check(
        calls,
        "DAG_execute",
        {"DAG_fitsRun", "DAG_Graph_tableRun", "DAG_Graph_permittedRun"},
        {"DAG_Space_loop", "DAG_Space_close", "DAG_fireCost", "DAG_readyCost"},
        {"DAG_witnessRun", "DAG_Reader_vec", "DAG_Codec_vec"},
    )
