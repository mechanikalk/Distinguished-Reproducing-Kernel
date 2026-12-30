"""Endpoint checks on the original signed scans. No Lean proof reads these values."""
from pathlib import Path
from runpy import run_path

scan = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
full, totals = scan["full"], scan["totals"]
LIMIT = scan["LIMIT"]
INDICES = range(LIMIT + 1)


def recover(rest):
    """Invert both prefix sums and then the divisor scan on this finite interval."""
    partial = [0] + [b-a for a, b in zip(rest, rest[1:])]
    row = [0] + [b-a for a, b in zip(partial, partial[1:])]
    for d in range(1, len(row)):
        for n in range(2*d, len(row), d):
            row[n] -= row[d]
    return row


def check(show=False):
    checks = recovered = 0
    if show:
        print("All entries below use N =", LIMIT)
        print(" A   B   t   i   j    j*U    change of rest    change of whole")
    for t in (1, 6, 210):
        keep = {p for p in scan["PRIMES"] if t % p}
        omega = full([int(n in keep) for n in INDICES])
        assert all(omega[n] == sum(n % p == 0 for p in keep) for n in range(1, LIMIT+1))
        assert omega[30] == sum(t % p != 0 for p in (2, 3, 5))
        unit = totals(omega)
        for A, B in scan["CURVES"]:
            rows = scan["layers"](A, B)
            whole = [totals(row) for row in rows[1:]]
            rest = [totals(full([0 if n in keep else v for n, v in enumerate(row)]))
                    for row in rows[:-1]]
            for i in range(len(whole)):
                back = recover(rest[i])
                assert all(back[n] == (0 if n in keep else rows[i][n]) for n in INDICES)
                for p in sorted(keep):
                    # Only count recoveries whose two composite indices are in the sample.
                    d = next((d for d in range(4, LIMIT//p+1)
                              if d not in scan["PRIMES"] and d % p and back[d]), None)
                    if d is not None:
                        assert back[d*p] == back[d]*rows[i][p]
                        recovered += 1
                        if show and (A, B, t, i, p) in ((0, 8, 1, 0, 11), (0, 8, 1, 1, 11)):
                            print(f"  G_{i}({p}) = G_{i}({d*p}) / G_{i}({d}) = "
                                  f"{back[d*p]} / {back[d]} = {rows[i][p]}")
                for d in range(i+1, len(whole)):
                    j = d-i
                    assert all(rows[d][p] == rows[i][p]+j for p in keep)
                    for n in INDICES:
                        assert whole[i][n]+j*unit[n]+rest[d][n] == whole[d][n]+rest[i][n]
                        if max(abs(whole[i][n]), abs(whole[d][n])) <= n*n:
                            assert rest[i][n]-rest[d][n] >= j*unit[n]-2*n*n
                        checks += 1
                    if show and i == 0 and j in (1, 2):
                        print(f"{A:2} {B:3} {t:3} {i:3} {j:3} {j*unit[-1]:8}",
                              f"{rest[d][-1]-rest[i][-1]:14} {whole[d][-1]-whole[i][-1]:15}")
    # On y²=x³−x, each of the three distinct abscissas has ordinate zero.
    # At every retained prime these are three different cells on one line.
    pts = [(-1, 0), (0, 0), (1, 0)]
    assert all(scan["general"]["error"](-1, 0, x, y) == 0 for x, y in pts)
    rows = scan["layers"](-1, 0)
    for p in scan["PRIMES"]:
        if scan["general"]["omitted"](-1, 0) % p:
            N = scan["general"]["count"](-1, 0, p)
            cells = {(x % p, y % p) for x, y in pts}
            assert len(cells) == 3
            assert N+rows[0][p] == (N-len(cells))+rows[3][p] == p+1
    if show:
        print("Distinct collinear cells pass the count test on y² = x³ − x.")
        print("Prime entries recovered in range", recovered)
        print("Endpoint identities checked", checks)
    return checks


if __name__ == "__main__":
    check(True)
