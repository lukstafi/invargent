"""Local functions beside packages and match arms over the order and the lattice
sort (#1389). Each function comes first over the order, then over the lattice."""

import re
import weakref

PRELUDE = """\
{levels}
datatype Lev : {sort}
datacons A : Lev Low
datacons B : Lev High
datatype P
datacons Pack : ∀{a}. Lev {a} ⟶ P
datatype Box : {sort}
datacons MkBox : ∀{a}. Lev {a} ⟶ Box {a}
datacons Sub : ∀{a}, {b}[{b} ≤ {a}]. Lev {b} ⟶ Box {a}
external let unknown : Bool = "true"
external let leq : ∀{a}, {b}[{b} ≤ {a}]. Lev {b} → Lev {a} → () = "fun _ _ -> ()"
external let low : ∀{a}[{a} ≤ Mid]. Lev {a} → () = "fun _ -> ()"
external let same : ∀{a}. Lev {a} → Lev {a} → () = "fun _ _ -> ()"
external let mk : ∀{a}. Lev {a} → ∃{b}[{a} ≤ {b}]. Lev {b} = "fun x -> x"
external let dn : ∀{a}. Lev {a} → ∃{b}[{b} ≤ {a}]. Lev {b} = "fun x -> x"
external let some : () → ∃{b}. Lev {b} = "fun _ -> A"
"""
ORDER = PRELUDE.format(levels="order Low ≤ Mid ≤ High", sort="order", a="o", b="p")
LATTICE = PRELUDE.format(levels="lattice Low ≤ High, Mid", sort="lattice", a="f", b="g")


def function(rnd):
    levels, functions = ["p", "q"], []  # What is in scope.
    made = 0

    def fresh(letter):
        nonlocal made
        made += 1
        return f"{letter}{made}"

    def level():
        kind = rnd.random()
        if kind < 0.06:
            return rnd.choice(["A", "B"])
        return levels[-1] if kind < 0.45 else rnd.choice(levels)

    def use():
        kind = rnd.random()
        if functions and kind < 0.45:
            return f"{rnd.choice(functions)} {level()}"
        if kind < 0.85:
            return f"leq {level()} {level()}"
        if kind < 0.9:
            return f"low {level()}"
        if kind < 0.94:
            return f"same {level()} {level()}"
        return f"(if unknown then {use()} else {use()})"

    def body_with(level_name, depth):
        levels.append(level_name)
        text = body(depth)
        levels.remove(level_name)
        return text

    def body(depth):
        kind = rnd.random()
        if depth <= 0 or (kind < 0.12 and made):
            return use() if rnd.random() < 0.75 else f"({use()}; {use()})"
        if kind < (0.45 if made else 0.8):
            name = fresh("w")
            package = rnd.choice([f"mk {level()}"] * 3 + [f"dn {level()}"] * 2 + ["some ()"])
            return f"let {name} = {package} in {body_with(name, depth - 1)}"
        if kind < 0.55:
            name = fresh("w")
            arm = body_with(name, depth - 1)
            return rnd.choice([f"(match k with Pack {name} -> {arm})",
                               f"(match b with MkBox {name} -> {arm} | Sub {name} -> {arm})"])
        name, param = fresh("h"), fresh("y")
        levels.append(param)
        opened = [level_name for level_name in levels if level_name[0] == "w"]
        kind = rnd.random()
        if kind < 0.15:
            inner = body(depth - 2)
        elif kind < 0.4 or not opened:
            inner = use()
        else:
            also = use()
            form = rnd.choice(["leq {0} {1}", "leq {0} {1}", "leq {1} {0}", "(leq {0} {1}; {2})"])
            inner = form.format(param, rnd.choice(opened), also)
        if rnd.random() < 0.2:
            inner = f"(if unknown then {inner} else {name} {rnd.choice([param, param, level()])})"
        levels.remove(param)
        functions.append(name)
        rest = body(depth - 1)
        functions.remove(name)
        return f"let rec {name} {param} = {inner} in {rest}"

    text = body(rnd.choice([2, 2, 3, 3, 4]))
    params = [name for name in "pqkb" if re.search(rf"\b{name}\b", text)] or ["p"]
    return f"let f = fun {' '.join(params)} -> {text}\n"


# For each `rnd`, the program over the lattice that is still to come.
pending = weakref.WeakKeyDictionary()


def program(rnd):
    if rnd in pending:
        return pending.pop(rnd)
    text = function(rnd)
    while "let rec" not in text:
        text = function(rnd)
    pending[rnd] = LATTICE + text
    return ORDER + text
