"""Check the two scan orders against the existing integral grid examples."""
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
general = rows["general"]


def square(g, r, L):
    n = r*r
    a = r-1
    front = sum((n+1-k*d)*g[d] for k in range(1, r+1) for d in range(1, n//k+1))
    tail = 0
    for d in range(1, r+1):
        weight = sum(n+1-k*d for k in range(r+1, n//d+1))
        assert abs(2*d*weight - n*(r-d)**2) <= 2*d*n
        tail += weight*g[d]
    total = rows["totals"](g)[a]
    cleared = sum((r-d)*g[d]*(L//d) for d in range(1, r))
    error = 2*L*tail+n*L*total-n*r*cleared
    assert abs(error) <= 2*n*L*sum(map(abs, g[1:r+1]))
    return front, tail, total, cleared, error


def verify():
    checks = dict(squares=0, jumps=0, masked=0, counts=0)
    for A, B in rows["CURVES"]:
        layers = rows["layers"](A, B)
        for i in rows["DEPTHS"]:
            g, h = layers[i:i+2]
            target = rows["totals"](h)
            for r in range(1, isqrt(rows["LIMIT"])+1):
                n = r*r
                L = lcm(*range(1, r+1))
                front, tail, total, cleared, E = square(g, r, L)
                assert target[n] == front+tail
                assert square(g, r, 7*L) == (front, tail, total, 7*cleared, 7*E)
                checks["squares"] += 1
                p = r-1
                if p not in rows["PRIMES"]:
                    continue
                m, rem = divmod(L, p)
                assert rem == 0 and m % p != 0
                unit = n*r*m
                assert (E + unit*g[p]) % p == 0
                J = square(h, r, L)[-1]
                assert (J-E+unit) % p == 0 and (J-E) % p != 0
                checks["jumps"] += 1
                if general["omitted"](A, B) % p == 0:
                    checks["masked"] += 1
                    continue
                # This tests the arithmetic for s distinct cells only.
                # The grid alone cannot decide freedom of a rational list.
                cells = sum(general["error"](A, B, x, y) % p == 0
                            for x in range(p) for y in range(p))
                assert cells+1 == general["count"](A, B, p)
                for s in range(cells+1):
                    c = cells-s
                    assert ((unit*c-E) % p == 0) == ((i-s) % p == 0)
                    checks["counts"] += 1
    return checks


if __name__ == "__main__":
    print("Exact finite checks", verify())
    print("A B i p L front tail T(p) cleared error residue jump_mod_p")
    for A, B in rows["CURVES"]:
        layers = rows["layers"](A, B)
        for p in (2, 5, 7):
            r = p+1
            L = lcm(*range(1, r+1))
            for i in rows["DEPTHS"]:
                result = square(layers[i], r, L)
                J = square(layers[i+1], r, L)[-1]
                print(A, B, i, p, L, *result, result[-1] % p, (J-result[-1]) % p)
