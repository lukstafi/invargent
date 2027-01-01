"""Toplevel tuples of functions, whose exports have several different texts (#1483).

A component can have an or-pattern, a clause that some texts leave out, a pattern
that OCaml cannot write, a hidden type that only some texts name, or a type that
OCaml makes less general than the interface. It needs `-allow_dead_code`."""

PRELUDE = """\
datatype Eq : type * type
datacons Refl : ∀a. Eq (a, a)
datatype W : type
datacons W : ∀a, b. Eq (a, b) * a * b ⟶ W b
datacons V : ∀a, b. Eq (a, b) * a * b ⟶ W b
datatype T : num
datacons K : T 1
datacons L : T 2
datacons M : T 3
datatype G : type
datacons GI : Int ⟶ G Int
datacons GS : Int ⟶ G String
external let id : ∀a. a → a = "fun x -> x"
external let bad : ∀a. a → a = "fun x -> x + 1"
external let pack : ∀a. a → ∃n[0 ≤ n]. (a, Integer n) = "fun x -> (x, 1)"
external let dup : ∀a, b[b = (a, a)]. a → b = "fun x -> (x, x)"
"""

# Each component with its type, which only some tuples state.
COMPONENTS = [
    ("1", "Integer 1"),
    ('"s"', "String"),
    ("()", "()"),
    ("id", "Int → Int"),
    ("bad", "Int → Int"),
    ("pack", None),
    ("dup", "Int → (Int, Int)"),
    ("fun x -> x", "Int → Int"),
    ("fun x y -> x", "Int → String → Int"),
    ("fun Refl x -> x", "Eq (Int, String) → Int → String"),
    ("fun Refl x -> (x, 1)", None),
    ("fun Refl -> fun Refl x -> x", None),
    ("fun e x -> match e with Refl -> x", None),
    ("fun (W (e, x, y)) -> y", "W Int → Int"),
    ("fun (W (e, x, y)) -> let k = fun Refl z -> z in let r = k e x in y", "W Int → Int"),
    ("function (W (e, x, y) | V (e, x, y)) -> let k = fun Refl z -> z in let r = k e x in y", "W Int → Int"),
    ("fun u -> let k = fun Refl x -> x in k", None),
    ("fun x -> let k = fun y -> y in k x", "Int → Int"),
    ('function K | L -> "a" | M -> "b"', "T 2 → String"),
    ('function K, (K | L) -> "a" | (L | M), _ -> "b" | _ -> "c"', "(T 1, T 2) → String"),
    ("function GI x -> x | GS y -> y", "G Int → Int"),
    ("function GI x, _ -> x | GS y, ! -> y", "(G Int, Int) → Int"),
    ('function GS _, _ -> "s" | GI _, (_ as L) -> assert false', "(G Int, T 1) → String"),
]


def program(rnd):
    options = rnd.choice(["", "#options -not_annotating_fun\n"])
    chosen = [rnd.choice(COMPONENTS) for _ in range(rnd.randint(2, 4))]
    names = [f"v{i}" for i in range(len(chosen))]
    nested = len(chosen) > 2 and rnd.random() < 0.5
    stated = all(ty for _, ty in chosen) and rnd.random() < 0.7

    def group(parts):
        return f"(({parts[0]}, {parts[1]}), {', '.join(parts[2:])})" if nested else f"({', '.join(parts)})"

    annotation = f" : {group([f'({ty})' for _, ty in chosen])}" if stated else ""
    # A tuple under one name has a single type, which OCaml can also make less general.
    pattern = "pair" if stated and rnd.random() < 0.5 else group(names)
    return f"{options}{PRELUDE}let {pattern}{annotation} =\n  {group([f'({e})' for e, _ in chosen])}\n"
