"""Exact, external matrix checks for trace-agreement. No numerical root finder."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

# Integer polynomials, low order first. The empty tuple is zero.
ZERO, ONE, Z = (), (1,), (0, 1)
IDENTITY = (ONE, ZERO, ZERO, ONE)


def trim(seq):
    a = list(seq)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)


def scale(q, a):
    return trim(q * x for x in a)


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    if not a or not b:
        return ZERO
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def remainder(a, b):
    while a and len(a) >= len(b):
        a = sub(a, (0,) * (len(a) - len(b)) + scale(Q(a[-1], b[-1]), b))
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return scale(Q(1, a[-1]), a) if a else ZERO


def step(n, u, h):
    """RHPrimeOrder.NormStep on a single scaled column."""
    j = add(h, mul(Z, u))
    return add(scale(n, u), j), j


def matrix(word, rh=False):
    u, h, v, g = ONE, (ONE if rh else ZERO), ZERO, ONE
    for n in word:
        u, h = step(n, u, h)
        v, g = step(n, v, g)
    return u, v, h, g


def trace(word):
    a, _, _, d = matrix(word)
    return add(a, d)


def gap(w, v):
    assert sorted(w) == sorted(v)
    return sub(trace(w), trace(v))


def delta(w, v):
    return tuple(sub(a, b) for a, b in zip(matrix(w), matrix(v)))


def eval_at(p, z):
    value = 0
    for a in reversed(p):
        value = value * z + a
    return value


def swap_formula(word):
    a, b, c, d, *tail = word
    u = matrix(tail, rh=True)[0]
    rev = matrix(tail[::-1], rh=True)[0]
    return scale(c - b, mul(Z, sub(scale(d, rev), scale(a, u))))


def next_norm(w, v, z):
    """The unique candidate when the slope is nonzero, even if inadmissible."""
    a, b, c, d = (eval_at(p, z) for p in delta(w, v))
    assert a + d == 0 and a != 0
    root = 1 - z - Q(z*b + c, a)
    for n in (2, 5, 9, 13, 17):
        assert eval_at(gap(w + (n,), v + (n,)), z) == a * (n - root)
    return root


FIVE = (2, 5, 9, 13, 17)
SIX = FIVE + (29,)
SIMPLE = (FIVE, (2, 9, 5, 13, 17))
OFF = ((2, 5, 9, 17, 13), (2, 5, 17, 13, 9))
ROTATED = (OFF[0], (17, 13, 9, 2, 5))
INSIDE = ((2, 13, 17, 5, 29), (2, 17, 5, 13, 29))
SWAP = ((13, 2, 29, 17, 9, 5), (13, 29, 2, 17, 9, 5))
STABLE = ((17, 9, 5, 13, 2, 29), (13, 5, 9, 17, 2, 29))
MODULUS = (68, 16, 1)  # z^2 + 16z + 68


def complex_pair(p):
    """Evaluate at -8+2i by exact reduction modulo its monic quadratic."""
    u, v = (remainder(p, MODULUS) + (0, 0))[:2]
    assert int(u) == u and int(v) == v
    return int(u - 8*v), int(2*v)


def extend(pair, *suffix):
    return tuple(w + suffix for w in pair)

# The same five norms and the same root -18, with different continuation rules.
ONLY_TWO = (FIVE, (5, 9, 2, 17, 13))
ANY_ONE = (OFF[0], (9, 17, 13, 5, 2))
ALL = (OFF[0], (2, 5, 13, 17, 9))


def examples():
    assert gap(*SIMPLE) == (0, 792, 44)
    assert eval_at(trace(FIVE), -18) == 21889
    assert next_norm(*SIMPLE, -18) == Q(34, 13)
    assert eval_at(gap(*extend(SIMPLE, 2)), -18) == -576
    assert eval_at(gap(*extend(SIMPLE, 2, 17)), -18) == 0
    assert next_norm(*ONLY_TWO, -18) == 2
    assert tuple(eval_at(p, -18) for p in delta(*ANY_ONE)) == (0, 996, 17928, 0)
    assert eval_at(gap(*extend(ANY_ONE, 2, 5)), -18) != 0
    assert tuple(eval_at(p, -18) for p in delta(*ALL)) == (0, 0, 0, 0)
    for pair in (ONLY_TWO, ANY_ONE, ALL):
        assert gap(*pair) and not eval_at(gap(*pair), -18)
    assert gap(*OFF) == gap(*ROTATED) == (0, -168, 4)
    assert eval_at(trace(OFF[0]), 42) == 371360917
    assert next_norm(*OFF, 42) == Q(5778, 2885)
    assert next_norm(*ROTATED, 42) == 9
    assert gap(*INSIDE) == (0, 72, -84)
    assert next_norm(*INSIDE, Q(6, 7)) == Q(58, 13)
    for k in range(1, 21):
        assert not eval_at(gap(*extend(ROTATED, *((9,) * k))), 42)
        assert not eval_at(gap(*extend(ONLY_TWO, *((2,) * k))), -18)
    assert gap(*SWAP) == gap(*STABLE) == scale(108, mul(Z, MODULUS))
    assert complex_pair(trace(SWAP[0])) == complex_pair(trace(STABLE[0])) == (117427, 92950)
    assert complex_pair(delta(*SWAP)[0]) == (9180, 5508)
    assert complex_pair(gap(*extend(SWAP, 0))) == (-35100, -21060)
    for n in SIX:
        assert complex_pair(gap(*extend(SWAP, n))) == (540*(17*n - 65), 324*(17*n - 65))
    for w in STABLE:
        assert tuple(map(complex_pair, matrix(w[:4]))) == (
            (-563, -756), (-112, -44), (984, 128), (109, -44))
    assert all(not remainder(p, MODULUS) for p in delta(*STABLE))
    print("Exact examples passed, including all four entries of the persistent off-line pair.")


def small_sequences():
    for size in range(4, 7):
        classes = Counter()
        for w in permutations(SIX[:size]):
            u, v, h, g = matrix(w, rh=True)
            assert sub(add(u, g), v) == trace(w) == trace(w[::-1])
            assert trace(w) == trace(w[1:] + w[:1])
            classes[trace(w)] += 1
            a, b, c, d, *tail = w
            actual = gap(w, (a, c, b, d, *tail))
            assert actual == swap_formula(w)
            coeff = (c-b) * (d-a)
            if size == 4:
                assert actual == scale(coeff, Z)
            elif size == 5:
                assert actual == scale(coeff, (0, tail[0]+1, 1))
            else:
                e, f = tail
                assert actual == scale(c-b, mul(Z, add(
                    scale(d-a, mul((e+1, 1), (f+1, 1))), (a*e-d*f,))))
        assert len(classes) == {4: 3, 5: 12, 6: 60}[size]
        assert set(classes.values()) == {2*size}
        print(size, "steps:", sum(classes.values()), "orders,", len(classes), "trace polynomials.")


def five_census():
    readings = {w: matrix(w) for w in permutations(FIVE)}
    totals = defaultdict(Counter)
    polynomials = Counter()
    seen = set()
    norms = set()
    for w, v in combinations(readings, 2):
        a, b, c, d = (sub(x, y) for x, y in zip(readings[w], readings[v]))
        diff = add(a, d)
        if not diff:
            continue
        assert len(diff) == 3 and diff[0] == 0 and diff[1] != 0
        z = Q(-diff[1], diff[2])
        key = frozenset((add(readings[w][0], readings[w][3]), add(readings[v][0], readings[v][3])))
        if key not in seen:
            seen.add(key)
            polynomials[z] += 1
        a, b, c, d = (eval_at(p, z) for p in (a, b, c, d))
        assert a + d == 0
        # Independently run the three detection extensions on the gap state.
        def move(difference, norm):
            l, r, g, h = difference
            j, k = g + z*l, h + z*r
            return norm*l + j, norm*r + k, j, k

        start = (a, b, c, d)
        two = move(start, 2)
        five = move(start, 5)
        both = move(two, 5)
        observed = all(state[0] + state[3] == 0 for state in (two, five, both))
        assert observed == (not any(start))
        t = totals[z]
        if not a:
            if not b and not c:
                t["every suffix"] += 1
            elif not z*b + c:
                t["any next"] += 1
            else:
                t["none"] += 1
        else:
            n = 1 - z - (z*b + c)/a
            if n >= 2 and n.denominator == 1:
                norms.add(int(n))
            if n in FIVE:
                one = move(start, n)
                again = move(one, n)
                assert one[0] + one[3] == again[0] + again[3] == 0
            t[int(n) if n in FIVE else "none"] += 1
    # The remaining integer candidates are even and exceed 2. Every Gaussian
    # integer of even norm is divisible by 1+i, a proper factor in this case.
    assert norms == set(FIVE) | {6, 10, 16}
    assert len(seen) == 66 and len(totals) == 26
    assert {r: p for r, p in polynomials.items() if r > 0} == {33: 1, 42: 2, 162: 2}
    assert {r for r, t in totals.items() if t["every suffix"]} == {-3, -6, -10, -14, -18}
    assert totals[-18] == Counter({"none": 336, "any next": 36, "every suffix": 36,
                                   2: 48, 5: 48, 9: 48, 13: 48})
    keys = ("none", *FIVE, "any next", "every suffix")
    joint = sum(totals.values(), Counter())
    assert [joint[k] for k in keys] == [4680, 312, 312, 312, 312, 312, 180, 180]
    assert sum(joint.values()) == 6600
    print("Five-step census. Each unordered pair of different polynomials gives 100 unordered pairs of paths.")
    rows = [("z", "polynomial pairs", *keys)]
    for z in sorted(totals):
        assert sum(totals[z].values()) == 100*polynomials[z]
        rows.append((z, polynomials[z], *(totals[z][k] for k in keys)))
    rows.append(("all", sum(polynomials.values()), *(joint[k] for k in keys)))
    for row in rows:
        print(*row, sep="\t")
    table = ["| " + " | ".join(map(str, row)) + " |" for row in rows]
    table.insert(1, "|" + "---:|" * len(rows[0]))
    saved = Path(__file__).with_name("FIVE.md").read_text()
    assert saved.split("<!-- census -->\n")[1] == "\n".join(table) + "\n"


def all_orders():
    # Enumerate every word once, keeping only a reference trace and running
    # monic gcd of its differences for each multiset. An empty gcd means that
    # all orders agree identically. All these checks are over Q[z].
    cases = 0
    for size in range(1, 9):
        alphabet = (2, 5, 9, 13) if size <= 6 else (2, 5, 9)
        reference, common = {}, {}
        for w in product(alphabet, repeat=size):
            key = tuple(sorted(w))
            t = trace(w)
            base = reference.setdefault(key, t)
            common[key] = gcd(common.get(key, ZERO), sub(t, base))
        for key, divisor in common.items():
            x, count = Counter(key).most_common(1)[0]
            if size <= 3 or count >= size-1:
                expected = ZERO
            elif count == size-2 and size % 2:
                expected = (0, x+1, 1)
            else:
                expected = Z
            assert divisor == expected, (key, divisor, expected)
        cases += len(common)
    print("Common-root classification passed for", cases, "multisets.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    examples()
    small_sequences()
    five_census()
    all_orders()
