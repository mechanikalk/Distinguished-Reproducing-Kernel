"""Exact Gaussian-rational helpers extracted from the original checked diagnostics."""
from fractions import Fraction as Q
ZERO=(Q(0),Q(0))
ONE=(Q(1),Q(0))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def neg(a):
    return (-a[0], -a[1])

def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def conj(a):
    return (a[0], -a[1])

def scale(c, a):
    return (c * a[0], c * a[1])

def div(a, b):
    return scale(1 / (b[0] ** 2 + b[1] ** 2), mul(a, conj(b)))

def determinant(matrix):
    """Gaussian elimination over Q(i), independent of the proposed determinant formula."""
    a = [row[:] for row in matrix]
    result = ONE
    for j in range(len(a)):
        pivot = next((k for k in range(j, len(a)) if a[k][j] != ZERO), None)
        if pivot is None:
            return ZERO
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            result = neg(result)
        result = mul(result, a[j][j])
        for k in range(j + 1, len(a)):
            factor = div(a[k][j], a[j][j])
            for l in range(j, len(a)):
                a[k][l] = add(a[k][l], neg(mul(factor, a[j][l])))
    return result

def total(values):
    out = ZERO
    for value in values:
        out = add(out, value)
    return out

def power(value, exponent):
    if exponent < 0:
        return div(ONE, power(value, -exponent))
    out = ONE
    for _ in range(exponent):
        out = mul(out, value)
    return out

def identity(d):
    return [[ONE if i == j else ZERO for j in range(d)] for i in range(d)]

def matmul(a, b):
    return [[total(mul(a[i][k], b[k][j]) for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]

def dagger(a):
    return [[conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]

def fractional_action(matrix, z):
    n = len(z)
    lift = [*z, ONE]
    image = [total(mul(a, b) for a, b in zip(row, lift)) for row in matrix]
    denominator = image[n]
    assert denominator != ZERO
    point = [div(value, denominator) for value in image[:n]]
    # Differentiate the quotient directly, rather than using the determinant formula.
    derivative = [[div(add(mul(matrix[i][j], denominator),
                           neg(mul(image[i], matrix[n][j]))), power(denominator, 2))
                   for j in range(n)] for i in range(n)]
    jacobian = determinant(derivative)
    assert jacobian == div(determinant(matrix), power(denominator, n + 1))
    return point, denominator, jacobian

def points(n):
    def vector(entries):
        return [*entries, *([ZERO] * (n - len(entries)))]

    return [
        [ZERO] * n,
        vector([(Q(1, 3), Q(0))]),
        vector([(Q(0), Q(1, 4))]),
        [(Q(i + 1, 8 * n), Q((-1) ** i, 10 * n)) for i in range(n)],
        [(Q((-1) ** i, 9 * n), Q(i + 1, 11 * n)) for i in range(n)],
    ]
