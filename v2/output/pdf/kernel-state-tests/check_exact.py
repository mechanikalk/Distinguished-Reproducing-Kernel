"""Exact arithmetic checks accompanying the DRK kernel/state manuscript.

Run with Python 3. Standard library only. These checks verify the finite
examples; the integral reproducing identity is an analytic theorem.
"""
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cmul(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def scale(a, s):
    return (a[0]*s, a[1]*s)


def ipow(k):
    return [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))][k % 4]


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n) + 1))


nodes = [F(1, 4), F(-1, 4)]
asym = [[1+x+2*y for y in nodes] for x in nodes]
assert asym == [[F(7,4), F(3,4)], [F(5,4), F(1,4)]]
prime = [[F(17,4)-7*x-3*y+4*x*y for y in nodes] for x in nodes]
assert prime == [[2,3], [5,7]]
gauss = [[(F(5,2)-4*x-2*y, F(5,4)-x+y-4*x*y) for y in nodes] for x in nodes]
assert gauss == [[(1,1),(2,1)],[(3,2),(4,1)]]
norms = [int(a*a+b*b) for row in gauss for a,b in row]
assert norms == [2,5,13,17] and all(is_prime(n) for n in norms)

constants = {
    2: [[2,3],[5,7]],
    3: [[2,3,5],[7,11,13],[17,19,23]],
    4: [[2,3,5,7],[11,13,17,19],[23,29,31,37],[41,43,47,53]],
    5: [[2,3,5,7,11],[13,17,19,23,29],[31,37,41,43,47],
        [53,59,61,67,71],[73,79,83,89,97]],
}
matrix_results = {}
for n, c in constants.items():
    z1, z2 = F(1,4), F(1,5)
    cycles = []
    for k in range(5):
        cycles.append([[cadd((F(c[r][s]), F(0)), scale(ipow(k*(2*r+1-2*s)),
                          z1**(2*r+1)*z2**(2*s))) for s in range(n)] for r in range(n)])
    assert cycles[0] == cycles[4]
    assert all(cycles[k][r][s] != cycles[k+1][r][s]
               for k in range(4) for r in range(n) for s in range(n))
    matrix_results[n] = {"entries": n*n, "exact_period": 4, "all_entries_change": True}
expected_top_left = [(F(9,4),F(0)),(F(2),F(1,4)),(F(7,4),F(0)),(F(2),F(-1,4)),(F(9,4),F(0))]
assert [a[0][0] for a in cycles] == expected_top_left

tensor_results = []
for n in range(1, 6):
    rank3 = [(2*(n*r+s)+1,2*t) for r in range(n) for s in range(n) for t in range(n)]
    rank4 = [(2*(n*r+s)+1,2*(n*t+u)) for r in range(n) for s in range(n)
             for t in range(n) for u in range(n)]
    assert len(set(rank3)) == n**3 and len(set(rank4)) == n**4
    assert all((p-q)%2 == 1 and p != q for p,q in rank3+rank4)
    tensor_results.append({"n":n,"rank3_count":n**3,"rank4_count":n**4,"nonzero_odd_weights":True})

defect_results = []
for d in range(2, 11):
    h = d-1
    before = F(4,3)**(d+1)
    after = (1-F(1,4*h*h))**(-(d+1))
    ratio = after/before
    assert ratio == F(3*h*h,4*h*h-1)**(d+1)
    assert (ratio == 1) if d == 2 else (0 < ratio < 1)
    if d == 3:
        assert before == F(256,81) and after == F(65536,50625)
        assert ratio == F(256,625) and after-before == -F(10496,5625)
    if d == 4:
        assert before == F(1024,243) and after == F(60466176,52521875)
        assert ratio == F(14348907,52521875)
        assert after-before == -F(39089119232,12762815625)
    defect_results.append({"d":d,"before":str(before),"after":str(after),"ratio":str(ratio)})

report = {"status":"PASS", "arithmetic":"exact rational pairs for complex numbers",
          "interpolation_tests":3,"gaussian_prime_norms":norms,
          "matrix_cycles":matrix_results,"tensor_tests":tensor_results,
          "kernel_probes":defect_results,
          "limits":"Finite checks; analytic proofs in manuscript. Not a test of every DRK realization."}
out = Path(__file__).with_name("exact-checks.json")
out.write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
