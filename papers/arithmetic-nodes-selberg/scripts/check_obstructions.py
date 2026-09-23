"""Exact finite checks for the Arithmetic Nodes / Selberg review.
These verify stated counterexamples, not RH or GRH. Standard library only.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path
import json


def det(a):
    a = [[Q(v) for v in row] for row in a]
    d = Q(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            d = -d
        p = a[i][i]
        d *= p
        for j in range(i + 1, len(a)):
            c = a[j][i] / p
            for k in range(i + 1, len(a)):
                a[j][k] -= c * a[i][k]
    return d


basis = list(product(range(3), repeat=2))
idx = {v: i for i, v in enumerate(basis)}
weights = [Q(1, 4), Q(1, 25)]  # prime norms 2 and 5, at s=2
k = [[Q(0) for _ in basis] for _ in basis]
for v, j in idx.items():
    for p, weight in enumerate(weights):
        nxt = list(v)
        nxt[p] += 1
        if tuple(nxt) in idx:
            k[idx[tuple(nxt)]][j] = weight
imk = [[Q(i == j) - k[i][j] for j in range(len(basis))] for i in range(len(basis))]
shift_det = det(imk)
euler = 1 / ((1 - weights[0]) * (1 - weights[1]))
assert shift_det == 1 and euler == Q(25, 18)

# The literal compact-continuation kernel at 0 and t=1/2.
compact_gram = [[Q(1), Q(1)], [Q(1), Q(1, 1) / (1 + Q(1, 4))**3]]
compact_det = det(compact_gram)
assert compact_det == -Q(61, 125)

# The true CH^2 normalized squared inner products for x=(1/q,0), y=(1/(3q),0).
def normalized_overlap_squared(q):
    a = Q(1, q*q)
    b = Q(1, 9*q*q)
    c = Q(1, 3*q*q)
    return ((1-a)*(1-b)/(1-c)**2)**3

g2 = normalized_overlap_squared(2)
g3 = normalized_overlap_squared(3)
assert g2 == Q(105, 121)**3 and g3 == Q(160, 169)**3 and g2 != g3

# A Carmichael number disproves replacing the totient criterion by Fermat congruences.
n = 561
units = [a for a in range(1, n) if gcd(a, n) == 1]
assert len(units) == 320 != n - 1
assert all(pow(a, n-1, n) == 1 for a in units)

# Correct multiplicities of scalar spherical harmonics on CP^2.
from math import comb
multiplicities = [comb(l+2, 2)**2 - comb(l+1, 2)**2 for l in range(6)]
assert multiplicities == [(l+1)**3 for l in range(6)]

out = {
    'scope': 'Exact finite counterexamples and identities; no zero-location proof.',
    'shift': {'dimension': len(basis), 'prime_norms': [2, 5], 's': 2,
              'det_I_minus_K': str(shift_det), 'inverse_determinant': str(1/shift_det),
              'two_prime_euler_product': str(euler)},
    'compact_continuation': {'points': ['0', '1/2'], 'gram_determinant': str(compact_det)},
    'normalized_CH2_overlap_squared': {'q=2': str(g2), 'q=3': str(g3)},
    'fermat_counterexample': {'n': n, 'phi_n': len(units),
                              'all_coprime_bases_pass': True, 'factorization': [3, 11, 17]},
    'CP2_scalar_multiplicities_l_0_to_5': multiplicities,
    'all_assertions_passed': True,
}
path = Path(__file__).resolve().parents[1] / 'results' / 'exact-checks.json'
path.write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out, indent=2))
