"""Chains of packages: each `efunction` returns a parameter, a number, a value
of any type, or what an earlier package of the chain returns (#1355, #1395)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let some : ∀a. Bool → a = "fun _ -> assert false"
"""


def program(rnd):
    names, chain = [], ""

    def arm():
        if not names:
            return rnd.choice(["u", "u", "v", "3", "some True"])
        calls = [f"{names[-1]} True", f"{names[-1]} False", f"{rnd.choice(names)} True"]
        return rnd.choice(["u", "v", "3", "some True"] + 3 * calls)

    for name in "abcd"[:rnd.choice([2, 2, 3, 3, 3, 4])]:
        chain += f"let {name} = efunction True -> {arm()} | False -> {arm()} in\n  "
        names.append(name)
    last = names[-1]
    result = rnd.choice([last, last, f"{last} True", f"let s = {last} True in s + 1",
                         f"let s = {last} True in below s u",
                         f"let s = {last} True in below 2 s"])
    return f"{PRELUDE}let f = fun u v ->\n  {chain}{result}\n"
