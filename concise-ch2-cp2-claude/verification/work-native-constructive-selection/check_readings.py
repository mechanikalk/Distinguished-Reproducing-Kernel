"""Cross-check the finite claim inventory and all seven omitted readings."""
from itertools import product
from check_entrypoint import V, W, read, require


def main():
    d = read(V / "claims.json")
    require(len(d["rules"]) == 40 and len(d["claims"]) == 30, "table size")
    fixed = {}
    tested = 0
    for assignment in d["unseeded_fixed_assignments"]:
        b = set(assignment["true_claims"])
        new = {r["conclusion"] for r in d["rules"] if set(r["premises"]) <= b}
        require(new == b, "not fixed")
        key = "".join(str(int(i in b)) for i in (0, 6, 9))
        require(key not in fixed, "duplicate pattern")
        fixed[key] = b
        checks = [11 in b or 12 in b, 12 in b or 15 in b, 25 not in b or 3 in b]
        require(checks == assignment["checks"], key)
        # m >= 3 has one common truth table for these three predicates.
        # The whole line implies its instance. These exhaust the three cases.
        for m, (whole, instance) in product(range(4), [(False, False), (False, True), (True, True)]):
            agrees = all((i in b) == p for i, p in zip(
                [11, 12, 15, 25, 3], [m != 0, m != 1, m <= 2, whole, instance]))
            require(agrees == (b == set(range(30)) and m == 2 and whole), (key, m, whole, instance))
            tested += 1
    require(len(fixed) == 7, "fixed assignments")
    slots = read(W / "foundation-progress.json")["readings"]
    require(slots == [11, 12, 15, 25, 3, 0, 2], "reading addresses")
    # Geometric existence of each row is proved by NativeReadingsMinimal.
    # Compare the seven bits separately to detect wrong addresses or masks.
    rows = [
        ("101", 1, False, True, True),
        ("101", 0, False, True, True),
        ("110", 1, False, True, True),
        ("011", 2, False, False, False),
        ("011", 2, True, False, False),
        ("111", 2, True, False, True),
        ("111", 2, True, True, False),
    ]
    for i, (key, m, line, match, repeat) in zip(slots, rows, strict=True):
        values = [m != 0, m != 1, m <= 2, line, line, match, repeat]
        mismatches = [j for j, p in zip(slots, values) if (j in fixed[key]) != p]
        require(mismatches == [i], (key, i, mismatches))
    print(f"PASS  {tested} abstract cases and {len(rows)} single omissions")


if __name__ == "__main__":
    main()
