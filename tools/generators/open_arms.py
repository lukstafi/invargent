"""A local function with an arm that returns a value of unknown index, beside arms that
return outer parameters and numbers, with several bounds on the result and on the outer
values, some of them numbers (#1472)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let some : ∀a. Bool → a = "fun _ -> assert false"
datatype Arm
datacons A : Arm
datacons B : Arm
datacons C : Arm
"""


def program(rnd):
    outer = ["u", "v"][:rnd.choice([1, 1, 2])]
    opened = ["x", "y"][:rnd.choice([1, 1, 1, 2])]
    arms = [rnd.choice(opened), rnd.choice(outer * 2 + [str(rnd.randrange(3, 8))])]
    if rnd.random() < 0.6:
        arms.append(rnd.choice(outer + opened + [str(rnd.randrange(3, 8))] * 2))
    rnd.shuffle(arms)
    cases = " | ".join(f"{name} -> {arm}" for name, arm in zip("ABC", arms))

    def bound(one, others):
        pair = [one, rnd.choice([other for other in others if other != one])]
        rnd.shuffle(pair)
        return f"below {pair[0]} {pair[1]}"

    number = str(rnd.randrange(1, 10))
    calls = [bound("r", outer * 3 + opened + [number])]
    if rnd.random() < 0.8:
        calls.append(bound(rnd.choice(opened), outer * 3 + ["r", number]))
    if rnd.random() < 0.5:
        calls.append(bound(rnd.choice(outer + ["r"]), [number]))
    rnd.shuffle(calls)
    end = rnd.choice(calls[-1:] * 4 + ["r", "a"])
    if end == calls[-1]:
        calls.pop()
    lets = "".join(f"let {name} = some True in\n  " for name in opened)
    uses = "".join(f"let _ = {call} in\n  " for call in calls)
    return (f"{PRELUDE}let f = fun {' '.join(outer)} ->\n  {lets}let a = efunction {cases} in\n"
            f"  let r = a {rnd.choice('AB')} in\n  {uses}{end}\n")
