"""Finite checks of the signed bounds and marked comparison. No input to Lean."""
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
drift = run_path(str(ROOT / "bsd-column-drift/readings.py"))
base, reader = drift["base"], drift["reader"]
curves, primes, limit = drift["curves"], drift["primes"], drift["limit"]
weight = drift["weight"]


def layer(a, b, i):
    """Pick one exclusion and pair of multipliers for this finite table."""
    before, after = reader["layers"](a, b)[i:i+2]
    t = base["omitted"](a, b)
    assert t and t % 2 == 0
    g = s = 1
    rows = {}
    for p in primes:
        if t % p == 0:
            continue
        if p <= 2*(i+1):
            t *= p
            continue
        count = base["count"](a, b, p)
        assert count + before[p] == p + i + 1
        column = []
        d, omitted = p, 2
        while d <= limit:
            if abs(before[d]) >= d:
                t *= p
                break
            column.append((d, omitted))
            d *= p
            omitted *= 2
        else:
            for d, omitted in column:
                gap = d - before[d]
                saving = d - abs(before[d])
                g = max(g, (count * (d // p) + gap - 1) // gap)
                s = max(s, (d + saving - 1) // saving)
                rows[d] = p, count, omitted
    return before, after, t, g, s, rows


def band(a, b, i, extra=1):
    before, after, t, g, s, rows = layer(a, b, i)
    t *= extra
    k = 3*s+1
    retained = {d for d in rows if t % rows[d][0]}
    cover = lcm(*(base["count"](a, b, p) for p in primes))
    credit = {}
    slack = [0]*(limit+1)
    negative = higher = 0
    for d in sorted(retained):
        p, count, omitted = rows[d]
        delta = after[d]-before[d]
        r = after[omitted]
        assert s*abs(before[d]) <= (s-1)*d and r >= 0
        assert g*(d-before[d]) >= count*(d//p)
        v = cover*(d+before[d]+r)//count
        assert v >= 0 and count*v == cover*(d+before[d]+r)
        credit[d] = v
        if d == p:
            assert r == i+1 and delta == 1
            assert max(p, before[d], r) <= s*count
            slack[d] = k*cover - cover - v
        else:
            higher += 1
            negative += delta < 0
            prev = d//p
            prior = after[omitted//2]
            assert delta == after[prev]
            assert d+before[d]+r+count*delta == p*(prev+before[prev])+2*r
            assert r <= (i+1)*prior and 2*r <= p*prior
            slack[d] = p*credit[prev] - v - cover*delta
            assert count*slack[d] == cover*(p*prior-2*r)
        assert slack[d] >= 0

    # Compute each total directly by the divisor pass and two running sums.
    def total(row):
        return reader["totals"](reader["full"](row))

    def selected(row):
        return total([x if d in retained else 0 for d, x in enumerate(row)])

    first, last = selected(before), selected(after)
    unit = total([int(d in retained and d in primes) for d in range(limit+1)])
    local = total(slack)
    for n in range(limit+1):
        change = last[n]-first[n]
        assert unit[n] <= g*change and change <= k*unit[n]
        # Sum the unused weight at each predecessor, including the final
        # power whose successor is beyond the current endpoint.
        rest = 0
        for d, v in credit.items():
            if d > n:
                break
            p = rows[d][0]
            gap = weight(n, d)-p*weight(n, p*d)
            assert gap >= 0
            rest += gap*v
        assert cover*(k*unit[n]-change) == local[n]+rest
    return len(retained), higher, negative, g, k, unit[-1], change


def across(a, b, extra=1):
    """One exclusion for every pair. Sum the complement independently."""
    steps = [layer(a, b, i) for i in range(8)]
    t = lcm(extra, *(step[2] for step in steps))
    retained = {d for d in steps[0][5] if gcd(d, t) == 1}
    assert all(retained == {d for d in step[5] if gcd(d, t) == 1} for step in steps)

    def total(row):
        return reader["totals"](reader["full"](row))

    unit = total([int(d in retained and d in primes) for d in range(limit+1)])
    columns, rests, complete = [], [], []
    for row in reader["layers"](a, b)[:9]:
        rough = [x if gcd(d, t) == 1 else 0 for d, x in enumerate(row)]
        column = total([x if d in retained else 0 for d, x in enumerate(rough)])
        rest = total([0 if d in retained else x for d, x in enumerate(rough)])
        full = total(rough)
        assert all(x+r == u for x, r, u in zip(column, rest, full))
        columns.append(column)
        rests.append(rest)
        complete.append(full)

    checked = 0
    for i, (_, _, _, g, _, _) in enumerate(steps):
        k = 0
        for j in range(i+1, len(columns)):
            k += 3*steps[j-1][4]+1
            for n, w in enumerate(unit):
                delta = columns[j][n]-columns[i][n]
                assert w <= g*delta and delta <= k*w
                assert (delta == 0) == (w == 0)
                assert complete[j][n] - (columns[i][n]+rests[j][n]) == delta
                checked += 1
    return checked


def marked(a, b):
    """At n = 9221 exclude every smaller prime, leaving just one column."""
    pole = run_path(str(ROOT / "bsd-pole-growth/readings.py"))
    cells, p, r = pole["cells"], 9221, 8
    assert all(p % j for j in range(2, isqrt(p)+1)) and base["omitted"](a, b) % p
    assert pole["fits"](a, b, p, r) and not pole["fits"](a, b, p, r+1)
    grid = cells["grid"](a, b, p)
    gate = cells["gate_codes"](2, r, p)
    points = {(x, y) for x, y in pole["gate"](r) if not base["error"](a, b, x, y)}
    assert grid & gate == {pole["code"](x, y, p) for x, y in points}
    assert len(grid) + 1 == base["count"](a, b, p)
    for i in range(8):
        first, last = (cells["uniform"]["value"](a, b, j, p) for j in (i, i+1))
        cut = p+i-len(grid-gate)
        assert weight(p, p) == 1 and last-first == 1 and cut-first == len(points)
        assert (cut > last) == bool(points)
    return len(points), cut-last


if __name__ == "__main__":
    cases = powers = higher = negative = 0
    print("At", limit, "on", curves[0], "with the layer exclusion")
    print("Depth, powers, higher powers, negative changes, g, k, unit, signed change")
    for curve in curves:
        for depth in range(8):
            for extra in (1, 5*7*11*17*23):
                result = band(*curve, depth, extra)
                if curve == curves[0] and extra == 1:
                    print(depth, *result)
                cases += 1
                powers += result[0]
                higher += result[1]
                negative += result[2]
    assert negative > 0
    print("Cases, endpoints, powers, higher powers, negative changes",
          cases, cases*(limit+1), powers, higher, negative)
    checked = sum(across(a, b, extra) for a, b in curves for extra in (1, 5*7*11*17*23))
    print("Checks on every pair of distinct depths and the shared remainder", checked)
    for curve, expected in [((-1, 1), (2, 1)), ((2, -1), (0, -1))]:
        observed = marked(*curve)
        assert observed == expected
        print("At 9221 with smaller primes excluded", curve,
              "marked hits and cut minus next at depths 0 through 7", *observed)
