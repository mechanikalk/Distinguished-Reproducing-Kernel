"""Exact polynomial checks for the proposed row expansion, with independent entries."""
from collections import Counter
from itertools import combinations, permutations, product


def sign(p):
    inversions = sum(x > y for k, x in enumerate(p) for y in p[k + 1:])
    return (-1) ** inversions


def clean(poly):
    return {m: c for m, c in poly.items() if c}


def term(edges):
    # One variable per directed edge. The sorted tuple is a commutative monomial.
    return tuple(sorted(edges))


def determinant(labels, chosen, special=None):
    """Rows in chosen are -A. The optional row is either u_j or A_j."""
    result = Counter()
    for p in permutations(labels):
        entries = []
        for k, col in enumerate(p):
            row, variable = k, k in chosen
            if special and k == special[0]:
                row, variable = special[1:]
            if variable:
                entries.append((row, col))
            elif row != col:
                break
        else:
            result[term(entries)] += sign(p) * (-1) ** len(chosen)
    return result


def coefficient(labels, m, special=None):
    if m < 0:
        return Counter()
    result = Counter()
    others = [k for k in labels if special is None or k != special[0]]
    for chosen in combinations(others, m):
        result.update(determinant(labels, chosen, special))
    return result


def principal(labels, m):
    result = Counter()
    for subset in combinations(labels, m):
        for p in permutations(subset):
            result[term(zip(subset, p))] += (-1) ** m * sign(p)
    return result


def power_trace(labels, r):
    """Independent closed-walk expansion for tr(A^r)."""
    return Counter(term(zip(walk, walk[1:] + walk[:1]))
                   for walk in product(labels, repeat=r))


def check(n):
    labels = range(n)
    coeff = [coefficient(labels, m) for m in range(n + 3)]
    traces = {r: power_trace(labels, r) for r in range(1, n + 3)}
    tests = 0
    for m in range(n + 3):
        assert clean(coeff[m]) == clean(principal(labels, m)), (n, m, "principal")
        tests += 1
    for m in range(n + 2):
        marked = Counter()
        for i in labels:
            marked.update(coefficient(labels, m, (i, i, True)))
            for j in labels:
                lhs = coefficient(labels, m, (i, j, False))
                lhs.subtract(coefficient(labels, m - 1, (i, j, True)))
                expected = clean(coeff[m]) if i == j else {}
                assert clean(lhs) == expected, (n, m, i, j, "row")
                tests += 1
        target = {a: -(m + 1) * c for a, c in clean(coeff[m + 1]).items()}
        assert clean(marked) == target, (n, m, "mark")
        convolution = Counter()
        for r in range(1, m + 2):
            for a, c in coeff[m + 1 - r].items():
                for b, d in traces[r].items():
                    convolution[term(a + b)] += c * d
        assert clean(convolution) == target, (n, m, "trace")
        tests += 2
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the polynomial checks.")
    print(sum(check(n) for n in range(6)), "polynomial equalities passed in sizes 0 through 5.")
