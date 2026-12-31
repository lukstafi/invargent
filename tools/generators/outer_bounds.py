"""Local functions whose arms return outer parameters, numbers and values of unknown
index, with bounds between the result and the outer values (#1425)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let some : ∀a. Bool → a = "fun _ -> assert false"
external let less : ∀m, n. Integer m → Integer n → Bool = "fun x y -> x <= y"
datatype Arm
datacons A : Arm
datacons B : Arm
datacons C : Arm
"""


def program(rnd):
    values = ["u", "v"]
    chain = ""
    for name in "xy"[:rnd.choice([0, 1, 1, 2])]:
        chain += f"let {name} = some True in\n  "
        values.append(name)

    def leaf(names):
        kind = rnd.random()
        if kind < 0.25:
            return str(rnd.randrange(0, 10))
        value = rnd.choice(names)
        return f"{value} + {rnd.randrange(1, 4)}" if kind > 0.88 else value

    functions = []
    for name in "ab"[:rnd.choice([1, 1, 1, 2])]:
        recursive = rnd.random() < 0.2
        own = rnd.random() < 0.2
        names = values + (["w", "w"] if own else [])

        def arm(last=False):
            if last and recursive:
                return f"{name} {'w ' if own else ''}A"
            if functions and rnd.random() < 0.5:
                callee, takes = rnd.choice(functions)
                return f"{callee} {rnd.choice(names) + ' ' if takes else ''}{rnd.choice('AB')}"
            return leaf(names)

        if rnd.random() < 0.15:
            arms = f"A -> (if less u v then {arm()} else {arm()}) | B -> {arm(True)} | C -> {arm()}"
        else:
            arms = f"A -> {arm()} | B -> {arm()}" + (
                f" | C -> {arm(True)}" if recursive or rnd.random() < 0.4 else "")
        chain += (f"let {'rec ' if recursive else ''}{name} = {'fun w -> ' if own else ''}"
                  f"efunction {arms} in\n  ")
        functions.append((name, own))
    results = []
    for result in "rs"[:rnd.choice([1, 1, 2])]:
        name, takes = rnd.choice(functions[-1:] * 2 + functions)
        chain += (f"let {result} = {name} {rnd.choice(values) + ' ' if takes else ''}"
                  f"{rnd.choice('AB')} in\n  ")
        results.append(result)

    def bound():
        one = rnd.choice(results * 3 + values)
        other = rnd.choice([v for v in values * 2 + results if v != one]
                           + [str(rnd.randrange(0, 10))])
        pair = [one, other]
        rnd.shuffle(pair)
        return f"below {pair[0]} {pair[1]}"

    for _ in range(rnd.choice([0, 1, 1, 2])):
        chain += f"let _ = {bound()} in\n  "
    end = rnd.choice([bound()] * 3 + [results[-1], functions[-1][0]])
    return f"{PRELUDE}let f = fun u v ->\n  {chain}{end}\n"
