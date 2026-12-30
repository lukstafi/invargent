"""Local functions, recursive or not, whose arms return each other's packages (#1397)."""

PRELUDE = """\
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let some : ∀a. Bool → a = "fun _ -> assert false"
datatype List : type * num
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀a, n [0≤n]. a * List(a, n) ⟶ List(a, n+1)
"""


def program(rnd):
    kind = rnd.choice(["int", "int", "pair", "list"])
    functions = []  # The name of each, and whether it takes the parameter y.
    chain = ""

    def leaf(own):
        number = rnd.randrange(1, 6)
        x = rnd.choice(["u", "u", "v"] + (["y"] * 3 if own else []))
        if kind == "int":
            return rnd.choice([str(number)] * 3 + ["u", "some True"])
        if kind == "pair":
            return f"({x}, {number})"
        return rnd.choice([f"LCons ({x}, LNil)", "LNil", f"LCons ({x}, LCons ({x}, LNil))"])

    def call(own):
        name, takes_y = rnd.choice(functions[-2:] + functions[-1:])
        argument = rnd.choice(["True", "False"])
        if takes_y:
            argument = rnd.choice(["u", "u", "v", "1"] + (["y"] * 4 if own else [])) + " " + argument
        text = f"{name} {argument}"
        return rnd.choice([text, text, text, f"(let r = {text} in r)"])

    for name in "abcd"[:rnd.choice([2, 2, 2, 3, 3, 4])]:
        own = rnd.random() < 0.3
        recursive = rnd.random() < 0.7

        def arm(last=False):
            if last and recursive and rnd.random() < 0.08:
                return f"{name} {'y ' if own else ''}True"
            if functions and rnd.random() < 0.8:
                return call(own)
            return leaf(own)

        def inner():
            if recursive and rnd.random() < 0.4:
                argument = rnd.choice(["y ", "y ", "u ", "1 "]) if own else ""
                text = f"{name} {argument}{rnd.choice(['True', 'False'])}"
                return rnd.choice([text, f"(let z = {text} in {leaf(own)})"])
            return arm()

        body = f"efunction True -> {arm()} | False -> {arm(last=True)}"
        if rnd.random() < 0.2:
            body = (f"efunction True -> (let rec i = efunction True -> {inner()} "
                    f"| False -> {inner()} in i False) | False -> {arm()}")
        chain += (f"let {'rec ' if recursive else ''}{name} = "
                  f"{'fun y -> ' if own else ''}{body} in\n  ")
        functions.append((name, own))
    name, own = functions[-1]
    last = name + (" u" if own else "")
    result = [name, name, f"{last} True", "u"]
    if kind == "int":
        result += [f"let s = {last} True in s + 1", f"let s = {last} False in below s 5",
                   f"let s = {last} False in below 1 s", f"let s = {last} True in below 3 s"]
    if kind == "pair":
        result += [f"let z, s = {last} True in below s 5", f"let z, s = {last} True in (s, z)"]
    return f"{PRELUDE}let f = fun u v ->\n  {chain}{rnd.choice(result)}\n"
