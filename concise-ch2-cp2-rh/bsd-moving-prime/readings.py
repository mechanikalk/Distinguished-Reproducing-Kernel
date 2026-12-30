"""Finite checks of the signed omission. Lean never reads these values."""
from pathlib import Path
from runpy import run_path


scan = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
full, totals = scan["full"], scan["totals"]
LIMIT = scan["LIMIT"]
D, S = 3, 4


def affine_cells(A, B, p):
    """List each hit once, with no projective point at infinity."""
    roots = [[] for _ in range(p)]
    for y in range(p):
        roots[y*y % p].append(y)
    return [(x, y) for x in range(p) for y in roots[(x**3+A*x+B) % p]]


def stride(row, p):
    result = [0]*len(row)
    result[p::p] = row[1:(len(row)-1)//p+1]
    return result


def earlier(whole):
    """Yield the exact maximum of |T(m)| / m² for 0 < m < n, starting at 0."""
    r, k = 0, 1
    for n in range(1, len(whole)):
        yield r, k
        if abs(whole[n])*k > r*n*n:
            r, k = abs(whole[n]), n*n


def check(show=False):
    endpoints = changes = traces = good = pairs = 0
    if show:
        print("Signed corrections at N =", LIMIT)
        print(" A   B   p   i   c   a    original    +p*T_pp    -a*T_p    omitted")
    for A, B in scan["CURVES"]:
        rows = scan["layers"](A, B)
        h = scan["general"]["omitted"](A, B)
        originals = [totals(row) for row in rows]
        bounds = [tuple(earlier(whole)) for whole in originals]
        for p in scan["PRIMES"]:
            if h % p == 0:
                continue
            pairs += 1
            a = rows[0][p]
            gap = S*(abs(a)+1) <= D*p
            good += gap
            cells = affine_cells(A, B, p)
            remaining = set(cells)
            # Omit before applying any divisor scans, even at large depths.
            omitted = [v if m % p else 0 for m, v in enumerate(rows[0])]
            for i, row in enumerate(rows):
                if i:
                    omitted = full(omitted)
                if i <= len(cells):
                    # Only check the cell arithmetic of bmv_trace. Local marks
                    # alone do not certify the span tests in BPySteps.
                    if i:
                        remaining.remove(cells[i-1])
                    c = len(remaining)
                    assert c+i+a == p and c+row[p] == p, (A, B, p, i)
                    traces += 1
                else:
                    c = None
                whole, observed = originals[i], totals(omitted)
                first = stride(row, p)
                y, z = totals(first), totals(stride(first, p))
                for n in range(1, LIMIT+1):
                    diff = whole[n]-observed[n]
                    assert diff == a*y[n]-p*z[n], (A, B, p, i, n)
                    if gap:
                        r, k = bounds[i][n-1]
                        assert S*k*abs(diff) <= D*r*n*n, (A, B, p, i, n)
                endpoints += LIMIT
                if gap:
                    changes += LIMIT
                if show and p == 11 and i in (0, 1, 2):
                    print(f"{A:2} {B:3} {p:3} {i:3} {c:3} {a:3} {whole[-1]:11}",
                          f"{p*z[-1]:10} {-a*y[-1]:9} {observed[-1]:10}")
    if show:
        print("Depths 0 through", len(rows)-1, "and endpoints 1 through", LIMIT)
        print("Distinct-cell count checks without span tests", traces)
        print("Signed endpoint identities", endpoints)
        print(f"Curve-prime pairs satisfying {S}*(|a|+1) <= {D}*p", good, "of", pairs)
        print("Earlier-endpoint bounds", changes)
    return endpoints


if __name__ == "__main__":
    check(True)
