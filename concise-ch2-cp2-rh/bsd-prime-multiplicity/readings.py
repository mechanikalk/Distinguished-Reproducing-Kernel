"""Finite checks of repeated prime factors. No data from here enters Lean."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
scans = run_path(str(ROOT / "bsd-prime-intersection/readings.py"))
value = run_path(str(ROOT / "bsd-uniform-loss/readings.py"))["value"]
reader = scans["reader"]
scan, stride, divide = (scans[k] for k in ("scan", "stride", "divide"))
LIMIT = 5000
DEPTHS = 4
# A, B, second prime, d. The first prime is 5. These values of d check
# the gap only on the indicated columns, independently of the Lean witness.
CASES = ((-1, 1, 11, 4), (0, 8, 13, 1))


def window(b, u, n):
    return b*u*u <= n+4


def descent():
    """Test the source endpoints q*m <= n <= q*(m+2), including both edges."""
    checked = 0
    for b in (1, 6, 8):
        for u in (1, 5):
            for r in (2, 5, 11, 13, 25):
                for q in (r, r*r):
                    for n in range(max(0, b*(r*u)**2-4), LIMIT+1):
                        for m in range(max(0, (n+q-1)//q-2), n//q+1):
                            assert q*m <= n <= q*(m+2)
                            assert window(b, r*u, n) and window(b, u, m)
                            checked += 1
    # At q=2, m=0 and n=4 the intermediate bound n+3 <= q*(m+3) fails.
    assert 2*0 <= 4 <= 2*(0+2) and 4+3 > 2*(0+3)
    return checked


def envelope(base, b):
    """Best square bound through m after imposing the unit window."""
    result = [Fraction(0)]
    for n in range(1, LIMIT+1):
        best = result[-1]
        if window(b, 1, n):
            best = max(best, Fraction(abs(base[n]), n*n))
        result.append(best)
    return result


def check(a, b, q, d):
    coeff = [0] + [value(a, b, 0, n) for n in range(1, LIMIT+1)]
    assert tuple(coeff[:reader["LIMIT"]+1]) == reader["coefficients"](a, b)
    s = d+1
    for p in (5, q):
        assert p in reader["PRIMES"] and reader["omitted"](a, b) % p
        assert s*(abs(coeff[p])+2) <= d*p
    lengths = {5**i*q**j: i+j for i in range(5) for j in range(3) if 5**i*q**j <= LIMIT}
    rows = {u: scans["select"](coeff, u, True) for u in lengths}
    complements = {u: scans["select"](coeff, u, False) for u in lengths}
    print(f"A={a}, B={b}, primes=(5, {q}), entries=({coeff[5]}, {coeff[q]}), d/s={d}/{s}")
    for depth in range(DEPTHS):
        totals = {u: scan(row) for u, row in rows.items()}
        rest = {u: scan(row) for u, row in complements.items()}
        for v in lengths:
            assert all(x == y+z for x, y, z in zip(totals[1], rest[v], totals[v]))
            for p in (5, q):
                if v % p:
                    continue
                u = v//p
                # At a repeated p, the second stride drops two occurrences.
                w = u//p if u % p == 0 else u
                first, second = stride(rows[u], p), stride(rows[w], p*p)
                assert all(z+p*y == coeff[p]*x for z, x, y in zip(totals[v], first, second))
        # At p² the wrong second stride misses exactly p units.
        assert totals[25][25] == coeff[5]**2-5
        assert stride(rows[5], 25)[25] == 0 and stride(rows[1], 25)[25] == 1
        for cutoff in (0, 6, 8):
            best = envelope(totals[1], cutoff)
            for u, length in lengths.items():
                if u == 1:
                    continue
                gain = Fraction(d, s)**length
                if u % 25 == 0 or u % (q*q) == 0:
                    assert gain < Fraction(d, s)**(int(u % 5 == 0)+int(u % q == 0))
                for n in range(max(1, cutoff*u*u-4), LIMIT+1):
                    # The least m with n <= u*m suffices by monotonicity.
                    upper = best[(n+u-1)//u]
                    assert abs(totals[u][n])*gain.denominator*upper.denominator <= (
                        n*n*gain.numerator*upper.numerator)
        print(f"  depth {depth}, T_25(25)={totals[25][25]}, T_25({LIMIT})={totals[25][-1]}, "
              f"T_{25*q}({LIMIT})={totals[25*q][-1]}, T_625({LIMIT})={totals[625][-1]}")
        if depth == 3:
            n = 625
            x, y, z = totals[1][n], rest[n][n], totals[n][n]
            assert abs(z) <= n*n < abs(y) and n*n < abs(x)
            assert complements[n][n] != scans["select"](rows[1], n, False)[n]
            print(f"  n=u={n}, square={n*n}, intersection={z}, complement={y}, full={x}")
        complements = {u: divide(row) for u, row in complements.items()}
        rows = {u: divide(row) for u, row in rows.items()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the finite comparisons are checked.")
    for case in CASES:
        check(*case)
    print(f"Checked {descent()} window transfers and all selected products through {LIMIT}.")
