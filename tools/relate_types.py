"""Ask z3 which of two inferred interfaces is the more general one.

`relate(base, new)` compares the texts of two `.gadti` files. NEW is at least as
general as BASE when every use of a BASE value is a use of the NEW one:

    for all variables of BASE that satisfy its guard, there are values for the
    variables of NEW that satisfy the guard of NEW, give the same parameters, and
    give a result that BASE promises too.

A result that is a package, `∃n[...].T`, promises what its bounds say, so a NEW
package must have no content that the BASE package lacks. The letter of a variable
tells its sort, as `var_letters` in `src/Defs.ml` does: the variables `n k i j m l`
are integers, also in the index of a `Num`, and `x y z w` are rationals. A variable
stands only for something of its own sort.

It interprets only the types of `val` items. The rest of the interface, with its
declarations and comments, has to be equal and is not read for its meaning. So the sort of a name
without arguments is unknown where it is an argument of a constructor: `Bool` in
`List Bool` is a type, and `Low` in `Lev Low` can be an element of the order or the
lattice. Where a variable would have to stand for such a name, there is no relation,
but a reason. A parameter or a result is always a type.

What it reads: interfaces that differ only in the types of `val` items, with the same
names in the same order. In a type: variables, constructors, tuples, functions,
packages in the result, and linear indices. In the brackets: linear `≤` and `=`, with
`min` and `max`. Anything else gives no relation but a reason: a package inside a
parameter or a constructor, a product of variables, and a guard over the order or the
lattice sort. So does a query that z3 does not answer in time, and a type on which this
module fails, such as one that is nested too deeply. A failure must not end the
comparison, which has other programs to report.

What it does not know: a fact that a datatype implies, such as that no list has a
negative length. A guard `0 ≤ n` counts as stronger than none, although no list
can tell them apart. A package and a type without one count as different types.
"""

from fractions import Fraction
from itertools import count
import math
import re
import subprocess
from typing import NamedTuple

import compare_hole_sweeps as sweeps

# z3 needs milliseconds for most pairs, and the limit ends the others. Its default tactic
# does not end when a query mixes integers with rationals, as the types of
# `tools/generators/fraction_gaps.py` do. This one eliminates the quantifiers first.
CHECK = "(check-sat-using (try-for (then qe smt) 3000))"

SORTS = {"nkijml": "Int", "xyzw": "Real", "abcrst": "type", "opq": "order", "efgh": "lattice"}
TOKEN = re.compile(r"\s*([^\W\d]\w*|\d+|[∀∃→≤=∧,.()\[\]+*/-])")


class Unread(Exception):
    """Why two types have no known relation."""


class Var(NamedTuple):
    name: str  # Its first letter tells the sort. No two binders share a name.


class Con(NamedTuple):
    name: str  # "→" and "," for functions and tuples.
    args: tuple


class Unsorted(NamedTuple):
    """A name without arguments as an argument of a constructor: a type, or an element
    of the order or the lattice."""
    name: str


class Index(NamedTuple):
    terms: dict  # The coefficient of each variable, and of None for the constant.


class Quantified(NamedTuple):
    """A package, or the type of a toplevel value."""
    names: list
    guard: str  # In SMT-LIB.
    body: object


def sort(name):
    return next((found for letters, found in SORTS.items() if name[0] in letters), None)


def number(name):
    """The sort of a variable in SMT-LIB, or None if it is no number."""
    return sort(name) if sort(name) in ("Int", "Real") else None


def sort_of(type_):
    if isinstance(type_, Var):
        return sort(type_.name)
    return "number" if isinstance(type_, Index) else "type"


def conjunction(formulas):
    return f"(and true {' '.join(formulas)})"


def plus(one, other, factor=1):
    terms = {name: one.get(name, 0) + factor * other.get(name, 0) for name in {**one, **other}}
    return {name: value for name, value in terms.items() if value}


def linear(relation, left, right):
    """`left relation right` in SMT-LIB, with whole coefficients. Without a rational
    variable it is a formula over `Int`, which z3 decides more often."""
    terms = plus(left, right, -1)
    scale = math.lcm(*(Fraction(value).denominator for value in terms.values()))
    whole = all(name is None or sort(name) == "Int" for name in terms)
    summands = []
    for name, value in terms.items():
        number = f"{abs(int(value * scale))}{'' if whole else '.0'}"
        number = f"(- {number})" if value < 0 else number
        variable = name if whole or name is None or sort(name) == "Real" else f"(to_real {name})"
        summands.append(number if name is None else f"(* {number} {variable})")
    zero = "0" if whole else "0.0"
    return f"({relation} (+ {' '.join([zero, zero, *summands])}) {zero})"


class Parser:
    """Reads the type of one `val`, as `pr_typscheme_with` in `src/Terms.ml` prints it."""

    def __init__(self, text, fresh):
        self.tokens, at, text = [], 0, text.rstrip()
        while at < len(text):
            token = TOKEN.match(text, at)
            if not token:
                raise Unread(f"{text[at:].split()[0]!r} in a type is not read")
            self.tokens.append(token[1])
            at = token.end()
        self.tokens.append("")
        self.at, self.fresh, self.scopes = 0, fresh, []

    def next(self):
        return self.tokens[self.at]

    def take(self, *wanted):
        """The next token if it is one of `wanted`, or whatever it is without them."""
        token = self.next()
        if wanted and token not in wanted:
            return None
        self.at += 1
        return token

    def need(self, token):
        if self.next() != token:
            raise Unread(f"{self.next() or 'the end'!r} in a type is not read")
        self.at += 1

    def variable(self, name):
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        raise Unread(f"{name!r} in a type is not read")

    def scheme(self):
        result = self.quantified("∀", self.type) if self.next() == "∀" else Quantified([], "true", self.type())
        self.need("")
        return result

    def quantified(self, symbol, body):
        self.need(symbol)
        scope = {}
        while self.next() not in ("[", "."):
            name = self.take()
            if not re.match(r"[a-z]", name) or not sort(name) or name in scope:
                raise Unread(f"{name!r} in a type is not read")
            scope[name] = f"{name}_{next(self.fresh)}"
            self.take(",")
        self.scopes.append(scope)
        atoms = []
        if self.take("["):
            atoms.append(self.atom())
            while self.take("∧"):
                atoms.append(self.atom())
            self.need("]")
        self.need(".")
        result = Quantified(list(scope.values()), conjunction(atoms), body())
        self.scopes.pop()
        return result

    def atom(self):
        left = self.side()
        relation = self.take("≤", "=")
        if not relation:
            raise Unread(f"{self.next() or 'the end'!r} in a guard is not read")
        right = self.side()
        if relation == "≤":
            return self.below(left, right)
        # An equation with `min` or `max` is two inequalities.
        return conjunction([self.below(left, right), self.below(right, left)])

    def side(self):
        """The name `min`, `max` or None, and the terms that it combines."""
        name = self.take("min", "max")
        if not name:
            return None, [self.sum()]
        self.need("(")
        terms = [self.sum()]
        self.need(",")
        terms.append(self.sum())
        self.need(")")
        return name, terms

    @staticmethod
    def below(left, right):
        # max(a, b) ≤ c and c ≤ min(a, b) ask for both, and the others for one of them.
        of_left, of_right = "or" if left[0] == "min" else "and", "or" if right[0] == "max" else "and"
        rows = (" ".join(linear("<=", one, other) for other in right[1]) for one in left[1])
        return f"({of_left} {' '.join(f'({of_right} {row})' for row in rows)})"

    def sum(self):
        total = self.product()
        while self.take("+"):
            total = plus(total, self.product())
        return total

    def product(self):
        result = {None: Fraction(-1 if self.take("-") else 1)}
        while True:
            factor = self.factor()
            if set(factor) - {None} and set(result) - {None}:
                raise Unread("a product of variables is not read")
            if set(factor) - {None}:
                result, factor = factor, result
            number = factor.get(None, 0)
            result = {name: value * number for name, value in result.items() if value * number}
            if not self.take("*") and not (self.next() == "(" or re.match(r"\w", self.next())):
                return result

    def factor(self):
        if self.take("("):
            result = self.sum()
            self.need(")")
            return result
        token = self.take()
        if token.isdigit():
            below = self.take() if self.take("/") else "1"
            if not below.isdigit() or not int(below):
                raise Unread(f"{below!r} in a fraction is not read")
            return {None: Fraction(int(token), int(below))}
        if token and number(token):
            return {self.variable(token): Fraction(1)}
        raise Unread(f"{token or 'the end'!r} in an index or a guard is not read")

    def type(self):
        left = self.component()
        return Con("→", (left, self.type())) if self.take("→") else left

    def component(self):
        if self.next() == "∃":
            return self.quantified("∃", self.component)
        token = self.take()
        if token == "(":
            args = self.arguments(self.type)
            return args[0] if len(args) == 1 else Con(",", args)
        if re.fullmatch(r"[A-Z]\w*", token):
            return Con(token, self.constructor_arguments())
        if re.fullmatch(r"[a-z]\w*", token) and not number(token):
            return Var(self.variable(token))
        raise Unread(f"{token or 'the end'!r} in a type is not read")

    def arguments(self, read):
        """What follows an opening parenthesis, up to the closing one."""
        args = []
        while not self.take(")"):
            args.append(read())
            if not self.take(",") and self.next() != ")":
                raise Unread(f"{self.next() or 'the end'!r} in a type is not read")
        return tuple(args)

    def constructor_arguments(self):
        token = self.next()
        if token == "(":
            self.take()
            return self.arguments(self.argument) or (Con(",", ()),)
        if token == "-" or token.isdigit():  # A number, or a fraction's minus sign.
            sign = -1 if self.take("-") else 1
            return (Index({name: sign * value for name, value in self.factor().items() if value}),)
        if re.match(r"[^\W\d]", token):
            self.take()
            if number(token):
                return (Index({self.variable(token): Fraction(1)}),)
            return (Unsorted(token) if token[0].isupper() else Var(self.variable(token)),)
        return ()

    def argument(self):
        """An index if its first number or name is one, and a type otherwise."""
        at = self.at
        while self.tokens[at] in ("(", "-"):
            at += 1
        token = self.tokens[at]
        if token.isdigit() or token and number(token):
            return Index(self.sum())
        type_ = self.type()
        alone = isinstance(type_, Con) and not type_.args and type_.name != ","
        return Unsorted(type_.name) if alone else type_


class Comparison:
    """The formula that says that one type can stand for another one.

    The type `new` is at hand, and the type `old` is expected. The formula chooses
    the variables of a scope in `old` after those of `new`, for a package, and before
    them, for a whole type. A type variable that it can choose has an entry in
    `level`, the depth of its scope, and gets its value by unification."""

    def __init__(self):
        self.level, self.chosen, self.values = {}, set(), {}

    def enter(self, names, level, chosen):
        self.level.update(dict.fromkeys(names, level))
        if chosen:
            self.chosen.update(names)

    def whole(self, new, old):
        self.enter(old.names, 0, False)
        self.enter(new.names, 1, True)
        return self.bind("exists", new.names, conjunction([new.guard, self.stands(new.body, old.body, 2)]))

    @staticmethod
    def bind(quantifier, names, body):
        numbers = " ".join(f"({name} {sort(name)})" for name in names if number(name))
        return f"({quantifier} ({numbers}) {body})" if numbers else body

    def stands(self, new, old, level):
        """The formula for two results."""
        new, old = self.value(new), self.value(old)
        if isinstance(new, Con) and isinstance(old, Con) and new.name == old.name == "→":
            return conjunction([self.equal(new.args[0], old.args[0]),
                                self.stands(new.args[1], old.args[1], level)])
        if isinstance(new, Quantified) and isinstance(old, Quantified):
            self.enter(new.names, level, False)
            self.enter(old.names, level + 1, True)
            body = conjunction([old.guard, self.stands(new.body, old.body, level + 2)])
            return self.bind("forall", new.names,
                             f"(=> {new.guard} {self.bind('exists', old.names, body)})")
        if isinstance(new, Quantified) or isinstance(old, Quantified):
            return "false"
        return self.equal(new, old)

    def value(self, type_):
        while isinstance(type_, Var) and type_.name in self.values:
            type_ = self.values[type_.name]
        return type_

    def equal(self, one, other):
        one, other = self.value(one), self.value(other)
        if isinstance(one, Quantified) or isinstance(other, Quantified):
            raise Unread("a package inside a parameter or a constructor is not compared")
        if one == other:
            return "true"
        if isinstance(one, Index) and isinstance(other, Index):
            return linear("=", one.terms, other.terms)
        for known, name in ((one, other), (other, one)):
            # A name can be both a type and an element of the order.
            if isinstance(name, Unsorted) and (isinstance(known, Var) and known.name in self.chosen
                                               or known == Con(name.name, ())):
                raise Unread(f"the sort of {name.name} as an argument is not known")
        for variable, type_ in ((one, other), (other, one)):
            if isinstance(variable, Var) and variable.name in self.chosen and sort_of(variable) == sort_of(type_):
                names = self.names(type_)
                if variable.name in names:
                    return "false"  # No finite type contains itself.
                if all(self.level[name] <= self.level[variable.name] for name in names):
                    self.values[variable.name] = type_
                    return "true"
                if not (isinstance(type_, Var) and type_.name in self.chosen):
                    raise Unread("a type variable stands for a type with a hidden index")
        if isinstance(one, Con) and isinstance(other, Con) and \
                (one.name, len(one.args)) == (other.name, len(other.args)):
            return conjunction([self.equal(*args) for args in zip(one.args, other.args)])
        return "false"

    def names(self, type_):
        type_ = self.value(type_)
        if isinstance(type_, Var):
            return {type_.name}
        if isinstance(type_, Index):
            return set(type_.terms) - {None}
        if isinstance(type_, Unsorted):
            return set()
        if isinstance(type_, Quantified):
            raise Unread("a package inside a parameter or a constructor is not compared")
        return set().union(*map(self.names, type_.args))


def covers(new, old):
    """Whether every use of `old` is one of `new`. Raise `Unread` if nothing tells."""
    formula = Comparison().whole(new, old)
    query = "".join(f"(declare-const {name} {sort(name)})\n" for name in old.names if number(name))
    query += f"(assert {old.guard})\n(assert (not {formula}))\n{CHECK}\n"
    answer = subprocess.run(["z3", "-in"], input=query, env=sweeps.environment(),
                            capture_output=True, text=True).stdout.strip()
    if answer not in ("sat", "unsat"):
        raise Unread(f"z3 says {answer or 'nothing'!r}")
    return answer == "unsat"


class Relation(NamedTuple):
    found: str  # "wider", "narrower", "equivalent", "unrelated" or "undecided".
    guard: bool  # Whether the types differ only in the brackets after their `∀`.
    reasons: tuple = ()  # Why it is undecided.


RELATIONS = ("wider", "narrower", "equivalent", "unrelated", "undecided")
VALUE = re.compile(r"val (\S+) :\s+(.*)", re.S)
GUARD = re.compile(r"\s*(∀[^.\[]*)\[[^\[\]]*\]")
BOUND = re.compile(r"\b[a-z]\w*_\d+\b")  # A name that the parser gives to a variable.




def without_guard(text):
    """What the types that differ from `text` only in the guard have in common."""
    text = GUARD.sub(r"\1", text, count=1)
    try:
        body = repr(Parser(text, count()).scheme().body)
    except Exception:  # Whatever it is, `relate` tells it.
        return " ".join(text.split())
    names = {}
    return BOUND.sub(lambda name: names.setdefault(name[0], f"{sort(name[0])}{len(names)}"), body)


def relate(base, new):
    """The relation of two different interfaces."""
    pairs = []
    items = [re.split(r"\n(?=\S)", text.strip()) for text in (base, new)]
    for one, other in zip(*items):
        if one.split() != other.split():
            pairs.append((VALUE.fullmatch(one), VALUE.fullmatch(other)))
    if len(items[0]) != len(items[1]) or not all(one and other and one[1] == other[1] for one, other in pairs):
        return Relation("undecided", False, ("the interfaces differ in more than the types of `val` items",))
    guard = all(without_guard(one[2]) == without_guard(other[2]) for one, other in pairs)
    covered, reasons = [], {}
    for which in (0, 1):  # Does the new type cover the base's, and the other way round?
        answers = set()
        for pair in pairs:
            fresh = count()
            try:
                old, more_general = (Parser(text[2], fresh).scheme() for text in (pair if which == 0 else pair[::-1]))
                answers.add(covers(more_general, old))
            except Exception as exc:
                answers.add(None)
                reasons[str(exc) if isinstance(exc, Unread) else f"{type(exc).__name__}: {exc}"] = None
        # A use that one item loses is lost, whatever the others say.
        covered.append(False if False in answers else None if None in answers else True)
    if None in covered:
        if covered[0] is False:
            reasons["some use of the base's type is none of the new one"] = None
        if covered[1] is False:
            reasons["some use of the new type is none of the base's"] = None
        return Relation("undecided", guard, tuple(reasons))
    return Relation({(True, False): "wider", (False, True): "narrower", (True, True): "equivalent",
                     (False, False): "unrelated"}[tuple(covered)], guard)
