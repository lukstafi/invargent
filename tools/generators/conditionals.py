"""Nested `if` and `eif` with one to three comparisons each, in front of calls with a
precondition, integers with a bound and assertions. Some `if` choose a function and are
applied at once (#1563). Where such a function matches on a type, the export has several
texts."""

PRELUDE = """\
external let pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
external let below : ∀i, j[i ≤ j]. Integer i → Integer j → Bool = "fun _ _ -> true"
external let abs : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = "fun n -> n"
external let same : ∀n. Integer n → Integer n = "fun n -> n"
external let root : ∀n[0 ≤ n]. Integer n → Integer n = "fun n -> n"
datatype Box : int
datacons Full : ∀n[0 ≤ n]. Integer n ⟶ Box n
datacons Debt : ∀n[n ≤ 0]. Integer n ⟶ Box n
datatype Tag : type
datacons TInt : Tag Int
datacons TBool : Tag Bool
external let inc : Int → Int = "fun n -> n + 1"
external let flip : Bool → Bool = "not"
"""


def program(rnd):
    number = rnd.random() < 0.25

    def operand(names):
        if rnd.random() < 0.4:
            return str(rnd.randrange(5))
        name = rnd.choice(names)
        return rnd.choice([name] * 4 + [f"{name} + 1", f"2 * {name}", f"same {name}", f"root {name}"])

    def condition(subjects, names):
        comparisons = []
        for _ in range(rnd.choice([1, 2, 2, 2, 3, 3])):
            sides = [rnd.choice(subjects), operand(names)]
            if sides[0] in sides[1]:
                sides[1] = str(rnd.randrange(5))
            rnd.shuffle(sides)
            comparisons.append(" <= ".join(sides))
        return " && ".join(comparisons)

    def leaf(names):
        if number:
            return rnd.choice([rnd.choice(names), operand(names)])
        kind = rnd.random()
        if kind < 0.35:
            return f"pos {rnd.choice(names)}"
        if kind < 0.6:
            return f"below ({operand(names)}) {rnd.choice(names)}"
        if kind < 0.7:
            return f"(let k = abs {rnd.choice(names)} in below 0 k)"
        return rnd.choice(["True", "False"])

    # An inner condition bounds other variables, so that few arms are unreachable.
    def body(names, others):
        if number or not others or rnd.random() < 0.4:
            return leaf(names)
        test = condition(others, names)
        if rnd.random() < 0.5:
            inner = names + ["z"]
            return (f"((if {test} then (fun z -> {leaf(inner)}) "
                    f"else (fun z -> {leaf(inner)})) {rnd.choice(names)})")
        other = "assert false" if rnd.random() < 0.05 else leaf(names)
        return f"(if {test} then {leaf(names)} else {other})"

    def tagged(names):
        function = lambda: rnd.choice([
            "(fun x -> match t with TInt -> inc x | TBool -> flip x)",
            "(fun x -> match t with TInt -> x | TBool -> flip x)",
            "(fun x -> match t with TInt -> 3 | TBool -> True)", "(fun x -> x)", "(fun _ -> w)"])
        chosen = f"(if {condition(names, names)} then {function()} else {function()})"
        if rnd.random() < 0.3:
            chosen = f"(if {condition(names, names)} then {chosen} else {function()})"
        scheme = rnd.choice(["", " : ∀a, n, m. Tag a → Integer n → Integer m → a → a"])
        return PRELUDE + f"let f{scheme} = fun t u v w -> {chosen} w\n"

    if rnd.random() < 0.2:
        return tagged(["u", "v"])
    names = ["u", "v", "w"]
    test = condition(["u", "v"], names)
    arms = body(names, ["w"]), body(names, ["w"])
    keyword = "eif" if number or rnd.random() < 0.15 else "if"
    whole = f"{keyword} {test} then {arms[0]} else {arms[1]}"
    if rnd.random() < 0.25:
        whole = f"match b with Full u -> {whole} | Debt u -> {leaf(names)}"
        return PRELUDE + f"let f = fun b v w -> {whole}\n"
    scheme = ""
    if keyword == "if" and rnd.random() < 0.2:
        known = rnd.choice(["[1 ≤ m]", "[1 ≤ n ∧ n ≤ m]", "[1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ k]"])
        scheme = f" : ∀n, m, k{known}. Integer n → Integer m → Integer k → Bool"
    return PRELUDE + f"let f{scheme} = fun u v w -> {whole}\n"
