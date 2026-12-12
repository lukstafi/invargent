"""Check selected list-to-array conversions in the Lean 4.19 generated C."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from JCA.Front.check_ir import IR, FUNCTION


def check_array(module, function):
    name = "l_JCA_" + function
    current = None
    scans, copies = [], []
    for line in (IR / (module + ".c")).read_text().splitlines():
        if match := FUNCTION.match(line):
            current = match[1]
        elif line.startswith("static "):
            current = None
        elif current == name:
            if "l_JCA_LowerRun_Meter_array" in line:
                raise SystemExit(f"Inspect non-inlined array conversion in {function}")
            if match := re.search(r"l_JCA_LowerRun_Meter_length___rarg\((x_\d+)\)", line):
                scans.append(match[1])
            if match := re.search(r"lean_array_mk\((x_\d+)\)", line):
                copies.append(match[1])
    if len(copies) != 1 or scans != copies:
        raise SystemExit(f"Expected one paired scan and copy in {function}, saw {scans}, {copies}")
    print(f"{function} checked one scan and one array conversion")


if __name__ == "__main__":
    check_array("LowerRun/Instance", "LowerRun_Instance_pack___rarg")
    if "--all" in sys.argv:
        check_array("Tandem/Meter", "Tandem_Meter_buildRun___rarg")
        check_array("GroupRun/Render", "GroupRun_buildRun___rarg")
        check_array("PairRun/Render", "PairRun_buildRun___rarg")
        check_array("BitRun/Verifier", "BitRun_Check_correctSize")
