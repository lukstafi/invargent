"""Two-implication JCA instances as recursion-free programs with one match.

Program(rows).source() is the program pgm(I) of round-48-programs.md. With
`--compiler` the script runs InvarGenT on the programs and checks each
inferred type against the instance with the unifier of round-25-binary.py.
Where the reduction supplies an answer, it also submits the answer and a
spoiled copy as type annotations.

A term is a tuple (symbol, child, ...) or ('var', name), as in
round-10-experiments.py. An instance is a list of two rows (premise,
conclusion), each a list of equations.
"""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import replay_support

sys.setrecursionlimit(1000000)
HERE = Path(__file__).resolve().parent


def sibling(name, file):
    spec = spec_from_file_location(name, HERE / file)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


binary = sibling('binary', 'round-25-binary.py')
fixed = sibling('fixed', 'round-26-fixed-template.py')
t, chains, F, V, f = binary.t, binary.chains, binary.F, binary.V, binary.f

# Type variables of the type sort start with one of a b c r s t.
VARIABLE = 'a'
# Symbols of an answer that are not symbols of the instance: a datatype that
# pgm(I) declares, and the function type.
DECLARED, ARROW = 'declared', ('arrow',)
# The names pgm(I) declares, and the type constructors InvarGenT has built in.
RESERVED = {'T', 'R', 'E1', 'E2', 'K1', 'K2', 'Use1', 'Use2', 'Tuple', 'Num', 'Integer',
            'Int', 'Float', 'Bytes', 'Char', 'Bool', 'String', 'Array'}


def variables_in_order(terms):
    seen = {}
    stack = list(reversed(terms))
    while stack:
        term = stack.pop()
        if t.is_var(term):
            seen.setdefault(term[1])
        else:
            stack.extend(reversed(term[1:]))
    return list(seen)


def tree_size(term, memo):
    if term not in memo:
        memo[term] = 1 if t.is_var(term) else 1 + sum(tree_size(c, memo) for c in term[1:])
    return memo[term]


def depth(term, memo):
    if term not in memo:
        memo[term] = 0 if t.is_var(term) or len(term) == 1 else 1 + max(
            depth(c, memo) for c in term[1:])
    return memo[term]


class Program:
    """pgm(I) for an instance I whose rows each have a unifiable D and C."""

    def __init__(self, rows, names=None):
        assert len(rows) == 2
        every = [side for prem, conc in rows for eq in prem + conc for side in eq]
        self.names = names or variables_in_order(every)
        self.rows = rows
        self.arity = {}
        for term in every:
            self._collect(term)
        self.type_names = {}
        for symbol in self.arity:
            self.type_names[symbol] = self._type_name(symbol)
        self.cases = []
        for prem, conc in rows:
            mu = t.unify(prem)
            assert mu is not None, 'a premise is not unifiable'
            indices = [t.apply(V(x), mu) for x in self.names]
            beta = variables_in_order(indices)
            nu = t.unify([(t.apply(l, mu), t.apply(r, mu)) for l, r in conc])
            assert nu is not None, 'a conclusion contradicts its premise'
            fields = [t.apply(V(x), nu) for x in beta]
            gamma = variables_in_order(fields)
            self.cases.append((indices, beta, fields, gamma))

    def _collect(self, term):
        stack = [term]
        while stack:
            node = stack.pop()
            if not t.is_var(node):
                assert self.arity.setdefault(node[0], len(node) - 1) == len(node) - 1
                stack.extend(node[1:])

    def _type_name(self, symbol):
        text = symbol if isinstance(symbol, str) else '_'.join(map(str, symbol))
        name = 'S' + re.sub(r'[^A-Za-z0-9]', '_', text)
        if isinstance(symbol, str) and re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', symbol):
            name = symbol[0].upper() + symbol[1:]
        while name in RESERVED or name in self.type_names.values():
            name += '_'
        return name

    def name_of(self, symbol):
        return symbol[1] if symbol[0] == DECLARED else self.type_names[symbol]

    def show(self, term, rename, out):
        """Append the type for a term. Iterative, since indices are deep."""
        stack = [term]
        while stack:
            node = stack.pop()
            if isinstance(node, str):
                out.append(node)
            elif t.is_var(node):
                out.append(rename[node[1]])
            elif node[0] == ARROW:
                out.append('(')
                stack.extend([')', node[2], ' → ', node[1]])
            elif len(node) == 1:
                out.append(self.name_of(node[0]))
            else:
                out.append(self.name_of(node[0]) + ' (')
                rest = [')']
                for child in reversed(node[1:]):
                    rest.extend([child, ', '])
                rest.pop()
                stack.extend(rest)

    def application(self, head, args, rename):
        out = [head]
        if args:
            out.append(' (')
            for k, arg in enumerate(args):
                if k:
                    out.append(', ')
                self.show(arg, rename, out)
            out.append(')')
        return ''.join(out)

    @staticmethod
    def declaration(name, arity):
        return f'datatype {name}' + (' : ' + ' * '.join(['type'] * arity) if arity else '')

    @staticmethod
    def scheme(bound, rename):
        return '∀' + ', '.join(rename[x] for x in bound) + '. ' if bound else ''

    def pattern_of(self, answer):
        """A solved answer as a tuple of indices. A variable without an equation
        is its own parameter."""
        given = {l[1]: r for l, r in answer}
        assert len(given) == len(answer) and all(t.is_var(l) for l, _ in answer)
        return [given.get(x, V(x)) for x in self.names]

    def source(self, pattern=None):
        """The program, with the type `T (pattern) → R` as an annotation if given."""
        lines = [self.declaration(self.type_names[s], n) for s, n in self.arity.items()]
        lines.append(self.declaration('R', 0))
        lines.append(self.declaration('T', len(self.names)))
        for i, (_, beta, _, _) in enumerate(self.cases, 1):
            lines.append(self.declaration(f'E{i}', len(beta)))
        for i, (indices, beta, fields, gamma) in enumerate(self.cases, 1):
            rename = {x: f'{VARIABLE}{k}' for k, x in enumerate(beta)}
            field = self.application(f'E{i}', [V(x) for x in beta], rename)
            result = self.application('T', indices, rename)
            lines.append(f'datacons K{i} : {self.scheme(beta, rename)}{field} ⟶ {result}')
            used = self.application(f'E{i}', fields, rename)
            lines.append(f'datacons Use{i} : {self.scheme(gamma, rename)}{used} ⟶ R')
        annotation = ''
        if pattern is not None:
            bound = variables_in_order(pattern)
            rename = {x: f'{VARIABLE}{k}' for k, x in enumerate(bound)}
            typ = self.application('T', pattern, rename)
            annotation = f' : {self.scheme(bound, rename)}{typ} → R'
        lines.append(f'let pick{annotation} = function K1 w -> Use1 w | K2 w -> Use2 w')
        return '\n'.join(lines) + '\n'

    def measure(self):
        size, deep = {}, {}
        indices = [term for case in self.cases for term in case[0] + case[2]]
        return {
            'variables': len(self.names),
            'fields': [len(case[1]) for case in self.cases],
            'index nodes': sum(tree_size(term, size) for term in indices),
            'index depth': max(depth(term, deep) for term in indices),
        }

    # Reading an inferred type back.

    def parse_type(self, text):
        """The pattern of an inferred type `T (...) → R`, with the scheme's
        variables as parameters. The compiler writes a unary application
        without parentheses, so the reader goes by the declared arities."""
        back = {name: symbol for symbol, name in self.type_names.items()}
        arity = {name: self.arity[symbol] for name, symbol in back.items()}
        arity.update({'T': len(self.names), 'R': 0})
        arity.update({f'E{i}': len(case[1]) for i, case in enumerate(self.cases, 1)})
        tokens = re.findall(r'[A-Za-z_][A-Za-z0-9_]*|[(),→]', text) + ['end']
        pos = 0

        def take(expected=None):
            nonlocal pos
            token = tokens[pos]
            assert expected is None or token == expected, (text, token, expected)
            pos += 1
            return token

        def atom():
            if tokens[pos] == '(':
                take('(')
                inner = arrow()
                take(')')
                return inner
            head = take()
            if head[0].islower():
                return V(('parameter', head))
            symbol = back.get(head, (DECLARED, head))
            if arity[head] == 0:
                return F(symbol)
            if arity[head] == 1:
                return F(symbol, atom())
            take('(')
            args = [arrow()]
            while tokens[pos] == ',':
                take(',')
                args.append(arrow())
            take(')')
            assert len(args) == arity[head], (text, head)
            return F(symbol, *args)

        def arrow():
            left = atom()
            if tokens[pos] == '→':
                take('→')
                return F(ARROW, left, arrow())
            return left

        whole = arrow()
        take('end')
        assert whole[0] == ARROW and whole[1][0] == (DECLARED, 'T') and whole[2] == F(
            (DECLARED, 'R')), text
        return list(whole[1][1:])

    def is_answer(self, pattern):
        return binary.verify(list(zip(map(V, self.names), pattern)), self.rows)


def inferred_type(interface, function):
    match = re.search(rf'^val {function} :(.*?)(?=^\S|\Z)', interface, re.M | re.S)
    body = match.group(1)
    return body.split('.', 1)[1] if '∀' in body else body


def run(compiler, name, text, timeout):
    """One compiler run, without the export to OCaml. Returns the outcome, its
    detail and the time: ('typed', interface), ('rejected', message),
    ('timeout', None), or ('crashed', status) when the compiler ended in any
    other way."""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / f'{name}.gadt'
        path.write_text(text, encoding='utf-8')
        interface = Path(tmp) / f'{name}.gadti'
        start = time.monotonic()
        try:
            done = subprocess.run([compiler, '-no_ml', path.name], cwd=tmp, text=True,
                                  capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return 'timeout', None, time.monotonic() - start
        elapsed = time.monotonic() - start
        message = [line for line in (done.stdout + done.stderr).splitlines() if line.strip()]
        if done.returncode == 0 and interface.exists():
            return 'typed', interface.read_text(encoding='utf-8'), elapsed
        # A program the compiler refuses ends with status 2 and a diagnostic.
        if done.returncode == 2 and message:
            return 'rejected', (message[1] if len(message) > 1 else message[0])[:80], elapsed
        return 'crashed', f'status {done.returncode}', elapsed


def describe(outcome, detail, timeout):
    return {'typed': 'accepted', 'rejected': f'rejected, {detail}',
            'timeout': f'no result in {timeout} s',
            'crashed': f'the compiler stopped, {detail}'}[outcome]


def replay(compiler, name, program, expect, answer, timeout):
    """Infer a type for pgm(I), then check a known answer and a spoiled one
    as annotations. `expect` says whether I has an answer."""
    m = program.measure()
    print(f'{name}: {m["variables"]} indices, fields {m["fields"]}, '
          f'{m["index nodes"]:,} index nodes of depth {m["index depth"]}, '
          f'{len(program.source().encode()):,} bytes; '
          f'{"has an answer" if expect else "has no answer"}')
    outcome, detail, elapsed = run(compiler, name, program.source(), timeout)
    if outcome == 'typed':
        scheme = ' '.join(inferred_type(detail, 'pick').split())
        assert program.is_answer(program.parse_type(scheme)), \
            f'{name}: the inferred type is not an answer'
        assert expect, f'{name}: a type for an instance without an answer'
        print(f'  inferred: {scheme}, an answer ({elapsed:.1f} s)')
    else:
        print(f'  inferred: {describe(outcome, detail, timeout)} ({elapsed:.1f} s)')
    if answer is None:
        return
    pattern = program.pattern_of(answer)
    outcome, detail, elapsed = run(compiler, name, program.source(pattern), timeout)
    assert outcome != 'rejected', f'{name}: the known answer is refused, {detail}'
    print(f'  the known answer as an annotation: {describe(outcome, detail, timeout)} '
          f'({elapsed:.1f} s)')
    if ('Y', 0) in program.names:
        # Spoil the first proof coordinate, as round-25-binary.py does.
        spoiled = [binary.A if x == ('Y', 0) else term
                   for x, term in zip(program.names, pattern)]
    else:
        # Exchange the two constants of the instance.
        swap = {'A': F('B'), 'B': F('A')}
        exchange = lambda term: term if t.is_var(term) else swap.get(
            term[0], F(term[0], *map(exchange, term[1:])))
        spoiled = [exchange(term) for term in pattern]
    assert not program.is_answer(spoiled)
    outcome, detail, elapsed = run(compiler, name, program.source(spoiled), timeout)
    assert outcome != 'typed', f'{name}: a spoiled answer is accepted'
    print(f'  a spoiled answer as an annotation: {describe(outcome, detail, timeout)} '
          f'({elapsed:.1f} s)')


def instances():
    """Name, rows, whether an answer exists, a known answer when one is built,
    and the order of the indices of T where the paper fixes one."""
    a, b = F('a'), F('b')
    x = V('x')
    y, z, u, q, h, k, v = map(V, 'yzuqhkv')
    A, B = F('A'), F('B')
    pair = lambda l, r: F('F', l, r)
    mark = lambda l, r: F('M', l, r)
    yield ('example43', [([(y, pair(A, x))], [(z, A)]), ([(y, pair(B, x))], [(z, B)])],
           True, None, ['x', 'y', 'z'])
    yield ('slot', [([(q, A)], [(y, pair(A, z))]), ([(q, mark(y, z))], [(y, u)])],
           True, None, ['q', 'y', 'z', 'u'])
    yield 'slot_unsolvable', [([(q, A)], [(y, pair(A, z))]),
                              ([(q, mark(y, z))], [(y, z)])], False, None, None
    # New symbols create answers: none over the constants A, B alone.
    crossing = [([(h, A), (k, B)], []), ([(u, v)], [(h, B), (k, A)])]
    for label, join in (('declared', lambda l, r: F((DECLARED, 'T'), l, r, l, r)),
                        ('arrow', lambda l, r: F(ARROW, l, r))):
        yield (f'two_constants_{label}', crossing, True, [(u, join(h, k)), (v, join(B, A))],
               None)

    def compiled(systems, sides, theta=None, paths=None):
        compiler = binary.Compiler(systems, sides)
        answer = compiler.certificate(theta, paths) if paths is not None else None
        return compiler.branches(), answer

    # The smallest two-chained systems: one rigid equation per group.
    rows, answer = compiled([([], (a, a)), ([], (a, a))], [0, 1], {}, [[], []])
    yield 'reduction_trivial', rows, True, answer, None
    rows, _ = compiled([([], (a, b)), ([], (a, a))], [0, 1])
    yield 'reduction_trivial_unsolvable', rows, False, None, None
    rows, answer = compiled([([(a, b)], (a, b)), ([], (x, x))], [0, 1],
                            {'x': a}, [[((), 0, 1)], []])
    yield 'reduction_one_step', rows, True, answer, None
    # The three-constraint system of round-25-binary.py.
    source = [([(a, b)], (f(x, a), f(b, b))), ([], (x, a)), ([(a, f(a, b))], (x, f(a, b)))]
    paths = [[((0,), 0, 1), ((1,), 0, 1)], [], [((), 0, 1)]]
    systems, data, proofs = chains.colored_proof(source, ['a', 'b'], {'x': a}, paths)
    rows, answer = compiled(systems, [0, 0, 1], data, proofs)
    yield 'reduction_three_constraints', rows, True, answer, None
    # The fixed pair of round 26 with a word in the blank; solvable on b*.
    for word in ('', 'b', 'c'):
        literal, source, compiler, _ = fixed.compile_word(word, False)
        answer = None
        if 'c' not in word:
            rewrites = [(tuple([1] * d), 0, 1) for d in reversed(range(len(word)))]
            _, data, proofs = chains.colored_proof(source, fixed.alphabet, {'z': literal},
                                                   [rewrites, []])
            answer = compiler.certificate(data, proofs)
        yield (f'fixed_pair_{word or "empty"}', compiler.branches(), 'c' not in word, answer,
               None)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--compiler', help='an InvarGenT executable; without it only the '
                        'translation is checked')
    parser.add_argument('--timeout', type=replay_support.positive_timeout, default=120,
                        help='seconds allowed for one program')
    parser.add_argument('--save', type=Path, help='write the programs to this directory')
    parser.add_argument('--save-annotated', action='store_true',
                        help='also save <name>_annot.gadt when a known answer is available')
    parser.add_argument('--only', help='run the instances whose name contains this text')
    args = parser.parse_args()
    if args.save_annotated and args.save is None:
        parser.error('--save-annotated requires --save')
    for name, rows, expect, answer, names in instances():
        if args.only and args.only not in name:
            continue
        program = Program(rows, names)
        if answer is not None:
            # The known answer of the instance, read as a tuple of indices.
            assert binary.verify(answer, rows)
        if args.save:
            args.save.mkdir(parents=True, exist_ok=True)
            (args.save / f'{name}.gadt').write_text(program.source(), encoding='utf-8')
            if args.save_annotated and answer is not None:
                annotated = program.source(program.pattern_of(answer))
                (args.save / f'{name}_annot.gadt').write_text(annotated, encoding='utf-8')
        if args.compiler:
            replay(str(Path(args.compiler).resolve()), name, program, expect, answer,
                   args.timeout)
        else:
            m = program.measure()
            print(f'{name}: {m["variables"]} indices, fields {m["fields"]}, '
                  f'{m["index nodes"]:,} index nodes of depth {m["index depth"]}')


if __name__ == '__main__':
    main()
