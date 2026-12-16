"""Finite checks of the paired-motion argument, independent of field axioms."""
from itertools import product
from collections import Counter
from fractions import Fraction
from math import isqrt

from examples import O, add, check, inverse, mul, norm


def orbit(add, start, moves):
    seen, todo = {start}, [start]
    while todo:
        x = todo.pop()
        for t in moves:
            y = add(x, t)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def check_group(n, counts):
    # The nonblank positions form an additive group of motion labels.
    # Composition is addition and "square" means composing a label with itself.
    group = list(product(range(n), repeat=2))
    zero = (0, 0)
    add = {(x, y): ((x[0]+y[0]) % n, (x[1]+y[1]) % n) for x, y in product(group, repeat=2)}
    plus = lambda x, y: add[x, y]
    neg = {x: ((-x[0]) % n, (-x[1]) % n) for x in group}
    square = {x: plus(x, x) for x in group}
    for a, b, c, d in product(range(n), repeat=4):
        # Enumerate every endomorphism whose square is the identity.
        if ((a*a+b*c) % n, (a*b+b*d) % n, (c*a+d*c) % n, (b*c+d*d) % n) != (1, 0, 0, 1):
            continue
        star = {x: ((a*x[0]+b*x[1]) % n, (c*x[0]+d*x[1]) % n) for x in group}
        partner = {x: neg[star[x]] for x in group}
        # The contact table has one partner per position, y = -x*.
        check(all(partner[partner[x]] == x for x in group), 'asymmetric contact')
        for x, h in product(group, repeat=2):
            check(partner[plus(x, h)] == plus(partner[x], partner[h]), 'paired action')
        forward = {h: plus(h, partner[h]) for h in group}
        backward = {h: plus(h, neg[partner[h]]) for h in group}
        common = set(forward.values())
        inverse = set(backward.values())
        check(all(partner[d] == d for d in common), 'common motion')
        check(all(partner[u] == neg[u] for u in inverse), 'inverse motion')
        reached = orbit(plus, zero, common | inverse)
        check(set(square.values()) <= reached, 'lost square')
        check((len(reached) == len(group)) == (len(set(square.values())) == len(group)),
              'global equivalence')
        counts['groups'] += 1
        if reached != set(group):
            counts['proper'] += 1
            counts['strict'] += set(square.values()) != reached
            continue
        counts['full'] += 1
        counts['both'] += len(common) < len(group) and len(inverse) < len(group)
        for h in group:
            decompositions = [(u, v) for u in inverse for v in common if plus(u, v) == h]
            check(decompositions, 'missing factorization')
            for u, v in decompositions:
                check(square[u] == backward[h] and square[v] == forward[h], 'square laws')
                counts['factors'] += 1
                for x in group:
                    for move, root in ((forward[h], v), (backward[h], u)):
                        y = plus(square[x], move)
                        check(square[plus(x, root)] == y, 'composition')
                        counts['compositions'] += 1


def repeated_names():
    # Two names per row. The right leg of the pair is independently
    # permuted, so a product may commute on rows but disagree on names.
    n = 5
    ids = list(product(range(n), range(2)))

    def row(p):
        return p[0]

    def move(h, mask, p):
        return (p[0]+h) % n, p[1] ^ ((mask >> p[0]) & 1)

    def contact(p, q):
        return (row(p) + row(q)) % n == 0

    pairs = [(h, mask, (mask*7+1) % (1 << n)) for h in range(n) for mask in range(1 << n)]
    for h, mask, other in pairs:
        for x, y in product(ids, repeat=2):
            check(contact(x, y) == contact(move(h, mask, x), move(-h, other, y)), 'lift')
    failures = 0
    for x, y in product(ids, repeat=2):
        # Construct a double step with the required final row, then
        # close the last output under equality of rows.
        h = next(t for t in range(n) if (row(x)+2*t) % n == row(y))
        middle = move(h, 0, x)
        raw = move(h, 0, middle)
        failures += raw != y
        check(row(raw) == row(y), 'wrong endpoint row')
        check(all(contact(raw, k) == contact(y, k) for k in ids), 'saturation')
        # The crossed moves realise each exact name using the same
        # saturated relation on both occurrences of the first leg.
        preimage = move(h, 0, middle)
        check(move(-h, 0, preimage) == middle and row(move(h, 0, middle)) == row(y),
              'backward, then forward')
    check(failures == 50, 'expected distinct representatives')
    print(len(pairs), 'paired permutations on duplicate names,', failures,
          'of 100 raw square endpoints need a change of representative.')


def fourth_power():
    # Check the polynomial identity used for the obstruction by all five
    # coefficients in the homogeneous degree-four polynomial. The separate
    # theorem ruling out a ground-field fourth root is not tested here.
    def times(p, q):
        out = [0]*(len(p)+len(q)-1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i+j] += a*b
        return out

    real_part, imaginary_part = [1, 0, -1], [0, 2, 0]
    lhs = [x+y for x, y in zip(times(real_part, real_part), times(imaginary_part, imaginary_part))]
    check(lhs == times([1, 0, 1], [1, 0, 1]) == [1, 0, 2, 0, 1], 'norm identity')
    print('Squared norm identity', lhs)


def signed_roots():
    # Sample only squares in Q[i], so that the required signed roots and
    # radii exist in the rational calculations. Use neither original
    # coordinate when constructing a root from z and the chosen radius.
    def root(r):
        s = abs(Fraction(r))
        t = Fraction(isqrt(s.numerator), isqrt(s.denominator))
        check(t*t == s, 'nonsquare real magnitude', s)
        return (t, 0) if r >= 0 else (0, t)

    grid = [Fraction(i, 3) for i in range(-9, 10)]
    numbers = {mul(w, w) for w in product(grid, repeat=2)}
    counts = Counter()
    for z in numbers:
        radius, _ = root(norm(z))
        for t in {radius, -radius}:
            u = add(z, (t, 0))
            if u == O:
                w = root(-t)
                counts['zero numerator'] += 1
            else:
                a = 2*(t + z[0])
                c = root(a)
                check(c != O and mul(u, u) == mul(mul(c, c), z), 'translation')
                w = mul(u, inverse(c))
                counts['real divisor' if a >= 0 else 'imaginary divisor'] += 1
            check(mul(w, w) == z, 'recovered square')
    check(len(counts) == 3, 'missing branch')
    print(len(numbers), 'Gaussian rational squares', dict(counts))


if __name__ == '__main__':
    counts = Counter()
    for modulus in range(2, 7):
        check_group(modulus, counts)
    check(counts['both'] > 0 and counts['strict'] > 0, 'missing controls')
    print(dict(counts))
    repeated_names()
    fourth_power()
    signed_roots()
