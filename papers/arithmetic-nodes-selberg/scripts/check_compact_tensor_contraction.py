#!/usr/bin/env python3
"""Exact compact-weight 1+2=3 contraction, complement, and determinant.

All matrix arithmetic uses Q(sqrt(2),sqrt(3)), represented by four rational
coefficients. No floating-point arithmetic or external package is used.
Run this script to print the certificate JSON to standard output.
"""
from fractions import Fraction
import json


class F:
    """a + b sqrt(2) + c sqrt(3) + d sqrt(6)."""
    __slots__ = ('v',)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = tuple(map(Fraction, (a, b, c, d)))

    def __add__(self, other):
        if not isinstance(other, F):
            other = F(other)
        return F(*(a+b for a, b in zip(self.v, other.v)))

    __radd__ = __add__

    def __neg__(self):
        return F(*(-a for a in self.v))

    def __sub__(self, other):
        return self+-other

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other, F):
            other = F(other)
        result = [Fraction(0)]*4
        for i, a in enumerate(self.v):
            for j, b in enumerate(other.v):
                common = i & j
                multiplier = (2 if common & 1 else 1)*(3 if common & 2 else 1)
                result[i ^ j] += multiplier*a*b
        return F(*result)

    __rmul__ = __mul__

    def conjugate(self, sign2, sign3):
        a, b, c, d = self.v
        return F(a, sign2*b, sign3*c, sign2*sign3*d)

    def inverse(self):
        numerator = self.conjugate(-1, 1)*self.conjugate(1, -1)*self.conjugate(-1, -1)
        norm = (self*numerator).v
        assert norm[1:] == (0, 0, 0) and norm[0] != 0
        return F(*(a/norm[0] for a in numerator.v))

    def __truediv__(self, other):
        if not isinstance(other, F):
            other = F(other)
        return self*other.inverse()

    def __eq__(self, other):
        if not isinstance(other, F):
            other = F(other)
        return self.v == other.v

    def __bool__(self):
        return any(self.v)

    def serialize(self):
        return [str(a) for a in self.v]


ZERO, ONE = F(), F(1)
ROOT2, ROOT3, ROOT6 = F(0, 1), F(0, 0, 1), F(0, 0, 0, 1)


def zeros(rows, columns):
    return [[ZERO for _ in range(columns)] for _ in range(rows)]


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    assert len(a[0]) == len(b)
    return [[sum((x*y for x, y in zip(row, column)), ZERO)
             for column in zip(*b)] for row in a]


def subtract(a, b):
    return [[x-y for x, y in zip(arow, brow)] for arow, brow in zip(a, b)]


def determinant(a):
    a = [row[:] for row in a]
    result = ONE
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return ZERO
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            result = -result
        diagonal = a[j][j]
        result *= diagonal
        for i in range(j+1, len(a)):
            if a[i][j]:
                ratio = a[i][j]/diagonal
                for k in range(j, len(a)):
                    a[i][k] -= ratio*a[j][k]
    return result


def sparse_columns(a):
    return [[{"row": i, "coefficients": entry.serialize()}
             for i, entry in enumerate(column) if entry]
            for column in zip(*a)]


def main():
    gamma_order = sorted(((a, b, 3-a-b) for a in range(4)
                          for b in range(4-a)), reverse=True)
    input_basis = []
    groups = []
    for gamma in gamma_order:
        # Within a 2+1 group put its doubled coordinate first.
        active = sorted((i for i in range(3) if gamma[i]),
                        key=lambda i: (-gamma[i], i))
        group = []
        for i in active:
            beta = tuple(gamma[j]-(i == j) for j in range(3))
            group.append(len(input_basis))
            input_basis.append({"i": i+1, "beta": beta, "gamma": gamma})
        groups.append(group)
    assert len(input_basis) == 18 and len(gamma_order) == 10
    delta = zeros(18, 10)
    complement_columns = []
    complement_labels = []
    for j, (gamma, group) in enumerate(zip(gamma_order, groups)):
        for row in group:
            multiplicity = gamma[input_basis[row]["i"]-1]
            delta[row][j] = {1: ROOT3/3, 2: ROOT6/3, 3: ONE}[multiplicity]
        if len(group) == 2:
            vector = [ZERO]*18
            vector[group[0]], vector[group[1]] = -ROOT3/3, ROOT6/3
            complement_columns.append(vector)
            complement_labels.append({"gamma": gamma, "type": "mixed"})
    triple_group = groups[gamma_order.index((1, 1, 1))]
    for coefficients, label in (([ROOT2/2, -ROOT2/2, ZERO], "triple-1"),
                                ([ROOT6/6, ROOT6/6, -ROOT6/3], "triple-2")):
        vector = [ZERO]*18
        for row, coefficient in zip(triple_group, coefficients):
            vector[row] = coefficient
        complement_columns.append(vector)
        complement_labels.append({"gamma": (1, 1, 1), "type": label})
    assert len(complement_columns) == 8
    e = transpose(complement_columns)
    m, estar = transpose(delta), transpose(e)
    q = subtract(identity(18), multiply(delta, m))
    w = m+estar
    checks = {
        "M_Delta_equals_I10": multiply(m, delta) == identity(10),
        "E_star_E_equals_I8": multiply(estar, e) == identity(8),
        "M_E_equals_zero": multiply(m, e) == zeros(10, 8),
        "Q_equals_E_E_star": q == multiply(e, estar),
        "Q_self_adjoint": q == transpose(q),
        "Q_squared_equals_Q": multiply(q, q) == q,
        "M_Q_equals_zero": multiply(m, q) == zeros(10, 18),
        "trace_Q_equals_8": sum((q[i][i] for i in range(18)), ZERO) == 8,
        "W_star_W_equals_I18": multiply(transpose(w), w) == identity(18),
        "W_W_star_equals_I18": multiply(w, transpose(w)) == identity(18),
        "det_W_equals_1": determinant(w) == ONE,
    }
    assert all(checks.values()), checks
    print(json.dumps({
        "scope": "Exact finite-dimensional compact kernel weights 1+2=3 on C^3; no zeta identity asserted.",
        "coefficient_field": "Q(sqrt(2),sqrt(3))",
        "coefficient_basis": ["1", "sqrt(2)", "sqrt(3)", "sqrt(6)"],
        "input_basis_order": input_basis,
        "reproduced_gamma_order": gamma_order,
        "complement_order": complement_labels,
        "Delta_sparse_columns": sparse_columns(delta),
        "E_sparse_columns": sparse_columns(e),
        "dimensions": {"tensor": 18, "reproduced": 10, "complement": 8},
        "checks": checks,
    }, indent=2))


if __name__ == "__main__":
    main()
