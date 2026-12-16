"""Small exact tests of arithmetic on rows of two signed tables.

These rational-axis samples use the given affine coordinate sum. They test
transport through row aliases, not the theorem recovering sum from incidence.
No finite sample establishes a law about the entire plane or infinite search.
"""
from fractions import Fraction

from finite_check import cut, finite, formulas, free, need, supported


def entry(sign, x, y):
    base = 1 + sign * x * y
    if sign == 1:
        return base ** 3
    return Fraction(1, base ** 3) if base else Fraction(0)


class Face:
    """Two names for each row, with equality evaluated by contact profiles."""

    def __init__(self, sign, ceiling=64):
        probes = [Fraction(0)] + [Fraction(s, k) for k in range(1, ceiling + 1)
                                 for s in (-1, 1)]
        self.names = []
        self.profile = {}
        self.coord = {}
        for n in range(ceiling + 1):
            # Zero has no contact. Each positive n has a separating probe
            # on the negative side for the compact face and positive for its partner.
            contacts = tuple(y for y in probes if entry(sign, n, y) == 0)
            expected = (Fraction(-sign, n),) if n else ()
            need(contacts == expected and contacts not in self.coord, ("separation", sign, n))
            self.coord[contacts] = n
            pair = (object(), object())
            self.names.append(pair)
            for label in pair:
                self.profile[label] = contacts
            need(pair[0] != pair[1] and self.same(*pair), "distinct aliases")

    def same(self, x, y):
        return self.profile[x] == self.profile[y]

    def plus(self, x, y, alias):
        # Coordinates are decoded from the contact profiles of the operands.
        i = self.coord[self.profile[x]]
        j = self.coord[self.profile[y]]
        need(i + j < len(self.names), "sum outside represented rows")
        return self.names[i + j][alias]

    def times(self, x, y, alias):
        count = acc = self.names[0][alias]
        unit = self.names[1][1 - alias]
        while not self.same(count, y):
            count = self.plus(count, unit, alias)
            acc = self.plus(acc, x, alias)
        return acc

    def term(self, term, env, alias):
        tag, a, *tail = term
        if tag == 'lit':
            return self.names[a][alias]
        if tag == 'ref':
            return env[a]
        left = self.term(a, env, alias)
        right = self.term(tail[0], env, 1 - alias)
        if tag == 'plus':
            return self.plus(left, right, alias)
        if tag == 'times':
            return self.times(left, right, alias)
        raise ValueError(tag)

    def holds(self, formula, env, alias, radius):
        tag, a, *tail = formula
        if tag == 'equal':
            return self.same(self.term(a, env, alias), self.term(tail[0], env, 1 - alias))
        if tag == 'conj':
            return self.holds(a, env, alias, radius) and self.holds(tail[0], env, alias, radius)
        if tag == 'disj':
            return self.holds(a, env, alias, radius) or self.holds(tail[0], env, alias, radius)
        if tag == 'neg':
            return not self.holds(a, env, alias, radius)
        if tag != 'exists':
            raise ValueError(tag)
        body = tail[0]
        # Both capped and bounded variables have a guard. An auxiliary
        # witness for u+k+1=v is strictly below v. Reject an inadequate
        # radius rather than silently treating any quantifier as truncated.
        match body:
            case ('conj', ('neg', ('exists', k, ('equal',
                    ('plus', ('plus', bound, ('ref', r)), ('lit', 1)), ('ref', i)))), _):
                need(k == r and a == i and k != i, "guard shape")
            case ('equal', ('plus', ('plus', _, ('ref', k)), ('lit', 1)), bound):
                need(k == a, "comparison shape")
            case _:
                raise ValueError("no finite search certificate")
        top = self.term(bound, env, alias)
        need(self.coord[self.profile[top]] <= radius, "insufficient search radius")
        # Evaluate the *whole* guard as arithmetic syntax, including the
        # auxiliary existential, instead of replacing it by an order test.
        row = self.names[0][alias]
        unit = self.names[1][1 - alias]
        for j in range(radius + 1):
            if self.holds(body, env | {a: row}, 1 - alias, radius):
                return True
            if j < radius:
                row = self.plus(row, unit, (alias + j + 1) % 2)
        return False


def run():
    sample = list(formulas())
    tests = passed = products = 0
    for sign in (1, -1):
        face = Face(sign)
        for i in range(9):
            for j in range(9):
                for x in face.names[i]:
                    for y in face.names[j]:
                        for a in (0, 1):
                            need(face.same(face.plus(x, y, a), face.names[i + j][1 - a]), "sum")
                            need(face.same(face.times(x, y, a), face.names[i * j][1 - a]), "product")
                            products += 1
        for f in sample:
            need(supported(f) and not free(f), "input scope")
            for cap in range(9):
                phi = cut(f, cap)
                need(supported(phi) and not free(phi), "guarded scope")
                expected = finite(phi, {})
                for alias in (0, 1):
                    result = face.holds(phi, {}, alias, 8)
                    need(result == expected, (sign, f, cap, alias, result, expected))
                    tests += 1
                    passed += int(result)
    print(products, "sum/product cases across two faces and both aliases")
    print(len(sample), "closed formulas,", tests, "signed row evaluations,", passed, "true")


if __name__ == "__main__":
    run()
