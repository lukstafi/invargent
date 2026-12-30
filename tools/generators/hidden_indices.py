"""Constructors whose hidden indices are chained, opened by a pattern of a
definition (#1388)."""

PRELUDE = """\
external type Cell : int = "int"
external type Rat : num = "float"
external let need : ∀n[n ≤ {most}]. Cell n → Bool = "fun _ -> true"
external let least : ∀n[{least} ≤ n]. Cell n → Bool = "fun _ -> true"
external let le : ∀n, m[n ≤ m]. Cell n → Cell m → Bool = "fun _ _ -> true"
"""


def program(rnd):
    hidden = ["i", "j", "k", "l"][:rnd.randint(2, 4)]
    indexed = rnd.random() < 0.4
    indices = hidden + (["m"] if indexed else [])

    def term(index):
        factor = rnd.choice([1, 1, 1, 2, 3])
        text = index if factor == 1 else f"{factor} {index}"
        return text if rnd.random() < 0.7 else f"{text} + {rnd.randint(1, 3)}"

    atoms = []
    for lower, upper in zip(indices, indices[1:]):
        relation = rnd.choice(["≤", "≤", "≤", "="])
        atoms.append(f"{term(lower)} {relation} {term(upper)}")
        if rnd.random() < 0.2:
            atoms.append(f"{upper} ≤ {lower} + {rnd.randint(1, 6)}")
    for index in hidden:
        if rnd.random() < (0.7 if index == hidden[-1] else 0.2):
            atoms.append(rnd.choice([f"{index} ≤ {rnd.randint(2, 12)}",
                                     f"{rnd.randint(0, 3)} ≤ {index}"]))
    rnd.shuffle(atoms)
    stored = [index for index in hidden if rnd.random() < 0.6] or [hidden[0]]
    if indexed and rnd.random() < 0.3:
        stored.append("m")
    source = PRELUDE.format(most=rnd.randint(2, 14), least=rnd.randint(0, 3))
    source += f"datatype Pk{' : int' if indexed else ''}\n"
    source += (f"datacons Pk : ∀{', '.join(indices)}[{' ∧ '.join(atoms)}]. "
               f"{' * '.join(f'Cell {index}' for index in stored)} ⟶ Pk{' m' if indexed else ''}\n")
    if indexed:
        kind = rnd.choice(["value", "call", "fixed"])
        bound = rnd.choice(["", f"[m ≤ {rnd.randint(2, 9)}]"])
        if kind == "value":
            declared, opened = f'∀m{bound}. Pk m = "Obj.magic 0"', "pk"
        elif kind == "call":
            declared, opened = f'∀m{bound}. () → Pk m = "fun _ -> assert false"', "pk ()"
        # A draw for every kind, as in the runs that the pull requests cite.
        fixed = rnd.randint(2, 9)
        if kind == "fixed":
            declared, opened = f'() → Pk {fixed} = "fun _ -> assert false"', "pk ()"
    else:
        declared, opened = '() → Pk = "fun _ -> assert false"', "pk ()"
    source += f"external let pk : {declared}\n"
    fields = [name if position == 0 or rnd.random() < 0.5 else "_"
              for position, name in enumerate("abcde"[:len(stored)])]
    rnd.shuffle(fields)
    pattern = f"({', '.join(fields)})" if len(fields) > 1 else fields[0]
    source += f"let Pk {pattern} = {opened}\n"
    if rnd.random() < 0.5:
        source += f"let r = let x = a in {rnd.choice(['need', 'least'])} x\n"
    return source
