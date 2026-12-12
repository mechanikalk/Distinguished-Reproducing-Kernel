"""Exhaust the rule table and cross-check finite incidence and readout examples.

All rule heads are below 30. This makes the unseeded fixed-point search
exhaustive. Shape samples use integer vectors in dimensions 0 through 3.
For all higher dimensions the same shape follows from NativeDiagramRanks.
Witness is excluded below two and supplied at two by the Lean results.
The higher-dimensional shape already fails, so both witness values are tested.
The signed examples use exact rational coordinates on the full chart and
total reciprocal at zero. They do not test recovery on a restricted ball.
"""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
CALCULUS = HERE.parent / "work-native-incidence-calculus"
SLOTS = (11, 12, 15, 3)


def require(ok, details):
    if not ok:
        raise ValueError(details)


def load_table():
    data = json.loads((CALCULUS / "claims.json").read_text())
    source = (CALCULUS / "NativeIncidenceClaims.lean").read_text()
    names = {n: int(i) for n, i in re.findall(r"^abbrev (\w+) : Nat := (\d+)$", source, re.M)}
    require(names == {c["name"]: c["index"] for c in data["claims"]}, "Claim names differ")
    require(sorted(names.values()) == list(range(30)), "Unexpected claim indices")
    groups = re.search(r"^def theory := (.*)$", source, re.M).group(1).split(" ++ ")
    rows = []
    for group in groups:
        block = source.split(f"def {group} : Table := [\n")[1].split("\n\n")[0]
        for line in block.splitlines():
            args, head = re.fullmatch(r"  \(\[([\w, ]+)\], (\w+)\)[,\]]", line).groups()
            rows.append(dict(index=len(rows), premises=[names[a] for a in args.split(", ")],
                             conclusion=names[head]))
    require(len(rows) == 40 and rows == data["rules"], "Lean and JSON rules differ")
    return [(set(r["premises"]), r["conclusion"]) for r in rows], data["unseeded_fixed_assignments"]


def fixed_points(rules):
    def update(bits):
        return {head for args, head in rules if args <= bits}

    # Monotonicity keeps every fixed point between the tightened bounds.
    def search(lower, upper):
        while lower <= upper:
            lo, hi = lower | update(lower), upper & update(upper)
            if lo != lower or hi != upper:
                lower, upper = lo, hi
            elif lower == upper:
                require(update(lower) == lower, "Invalid fixed point")
                yield lower
                return
            else:
                bit = min(upper - lower)
                yield from search(lower | {bit}, upper)
                yield from search(lower, upper - {bit})
                return

    return list(search(set(), set(range(30))))


def pattern(bits):
    return "".join("1" if i in bits else "0" for i in (0, 6, 9))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def shape(m):
    points = list(product((-1, 0, 1), repeat=m))
    rows = [{y for y in points if dot(x, y) == -1} for x in points]
    shared = max((len(a & b) for a, b in combinations(rows, 2)), default=0)
    edge, fork, box = any(rows), shared >= 1, shared >= 2
    require((edge, fork, box) == (m > 0, m >= 2, m >= 3), ("Unexpected shape", m))
    return edge, not edge or fork, not box


def check_reports():
    rules, archived = load_table()
    masks = fixed_points(rules)
    require(len(masks) == len(archived) == 7, "Expected seven fixed assignments")
    require(sorted(sorted(s) for s in masks) == sorted(r["true_claims"] for r in archived),
            "Fixed supports differ from the archive")
    by_pattern = {pattern(s): s for s in masks}
    require(len(by_pattern) == 7 and by_pattern["111"] == set(range(30)), "Invalid mask keys")
    shapes = [shape(m) for m in range(4)]
    shape_pass, report_pass = [], []
    for key, bits in by_pattern.items():
        observed = tuple(i in bits for i in SLOTS)
        for m, expected in enumerate(shapes):
            if observed[:3] == expected:
                shape_pass.append((m, key))
            for witness in ((False, True) if m == 3 else (m == 2,)):
                if observed == expected + (witness,):
                    report_pass.append((m, key))
    require(sorted(shape_pass) == [(2, "011"), (2, "111")], shape_pass)
    require(report_pass == [(2, "111")], report_pass)

    # Read the individual omission examples and their assignments from Lean.
    controls = (HERE / "NativeReportControls.lean").read_text()
    checks = (HERE.parent / "work-native-constructive-selection" / "NativeIndependentChecks.lean").read_text()
    require("def slots : List Nat := [11,12,15,3]" in controls, "Report addresses changed")
    omissions = []
    for i, m, name in re.findall(r"Miss (\d+) (\d+) (without[ABC])", controls):
        flags = re.search(rf"def {name} := bits \(pattern ([a-z ]+)\)", checks).group(1).split()
        key = "".join({"true": "1", "false": "0"}[flag] for flag in flags)
        bits = by_pattern[key]
        i, m = int(i), int(m)
        expected = shapes[m] + (m == 2,)
        bad = [j for j, truth in zip(SLOTS, expected) if (j in bits) != truth]
        require(bad == [i], ("Incorrect omission", i, m, name, bad))
        omissions.append((i, m, key))
    require(omissions == [(11, 1, "101"), (12, 0, "101"), (15, 1, "110"), (3, 2, "011")],
            omissions)
    print("PASS  40 rules, 7 fixed masks, 4 shape classes, 4 omissions. "
          "The full report selects dimension 2 and mask 111.")


def check_readouts():
    # Standard frame. Form the area using both stretched basis vectors.
    zero, e, f = (0, 0), (1, 0), (0, 1)
    points = list(product((-1, Fraction(-1, 2), 0, Fraction(1, 2), 1), repeat=2))

    def read(x, y, compact):
        a, b = x if compact else (-x[0], -x[1])
        c, d = y
        r = 1 + a*c + b*d
        u = (r*(1 + a*c), r*b*c)
        v = (r*a*d, r*(1 + b*d))
        area = u[0]*v[1] - u[1]*v[0]
        require(area == r**3, ("Area", x, y, compact))
        return (area if compact else (Fraction(1)/area if area else 0), 0)

    for compact in (True, False):
        def constant(x):
            return read(x, zero, compact) == read(x, e, compact) == read(x, f, compact)

        require([x for x in points if constant(x)] == [zero], "Origin")
        require(read(zero, zero, compact) == e, "Axis")
        for x, y in product(points, repeat=2):
            recovered = constant(read(x, y, compact))
            require(recovered == (dot(x, y) == (-1 if compact else 1)), (x, y, compact))
            if not compact:
                # Use the chart meaning of reflection at nonzero points.
                recovered = x != zero and constant(read((-x[0], -x[1]), y, False))
            require(recovered == (dot(x, y) == -1), ("Incidence", x, y, compact))
    print("PASS  625 rational pairs per sign on the full chart, including zero reciprocal. "
          "Sampled row tests recover the origin, axis and incidence.")


if __name__ == "__main__":
    check_reports()
    check_readouts()
