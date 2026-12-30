"""Finite checks for simultaneous reproduction of the four A,D patterns.

This compares recorded answers only. It makes no assumption about an
evaluation procedure. These are illustrative tables, not Lean solutions.
Run with python3 -B repeating_roles.py next to growing_comparisons.py.
"""

from growing_comparisons import extensions


SEED = ("111", "011", "001")  # A,B,C


def reproduces(old, new, image):
    """Use the same image for a name as an answerer and as a question."""
    assert len(image) == len(old)
    return all(old[i][j] == new[u][v]
               for i, u in enumerate(image) for j, v in enumerate(image))


def family(bits, n):
    """A sufficient construction. Give every earlier,later pair the seed bits."""
    members = [0] + list(range(3, n))  # A,D,E,...
    result = [list(row) + ["?"] * (n - 3) for row in SEED]
    result.extend([["?"] * n for _ in range(n - 3)])
    for k, i in enumerate(members):
        result[i][i] = SEED[0][0]
        for t in (1, 2):
            result[i][t] = SEED[0][t]
            result[t][i] = SEED[t][0]
        for j in members[k+1:]:
            result[i][j], result[j][i] = bits
    return tuple("".join(row) for row in result)


def distinct(t):
    return t[0] != t[3] or any(row[0] != row[3] for row in t)


def check():
    four = [t for t in extensions(SEED) if reproduces(SEED, t, [3, 1, 2])]
    assert len(four) == 4
    print("AD,DA | shift | shift + keep A | shift + replace A only | all three")
    for t in sorted(four):
        bits = t[0][3] + t[3][0]
        assert family(bits, 4) == t
        assert distinct(t) == (bits != "11")
        candidates = list(extensions(t))
        assert len(candidates) == 512
        # Every set is a collection of complete five-name tables. Intersect
        # the sets to enforce the checks on exactly the same candidate.
        def passing(image):
            return {q for q in candidates if reproduces(t, q, image)}

        shift = passing([3, 1, 2, 4])       # A -> D, D -> E
        keep_a = passing([0, 1, 2, 4])      # A stays, D -> E
        keep_d = passing([4, 1, 2, 3])      # A -> E, D stays
        common = shift & keep_a
        crossed = shift & keep_d
        all_three = common & keep_d
        assert len(shift) == 4
        assert {q[0][4]+q[4][0] for q in shift} == set(("00","01","10","11"))
        assert common == {family(bits, 5)}
        assert len(crossed) == (4 if bits[0] == bits[1] else 0)
        assert len(all_three) == (1 if bits[0] == bits[1] else 0)
        if bits == "11":
            assert sum(distinct(q) for q in shift) == 3
        print(bits, len(shift), len(common), len(crossed), len(all_three), sep="   ")

        # Spot checks of the general construction. Every order-preserving
        # placement of the old members into a list one member longer works.
        for n in range(4, 24):
            old, new = family(bits, n), family(bits, n+1)
            assert distinct(new) == (bits != "11")
            members = [0] + list(range(3, n+1))
            for skip in members:
                selected = [i for i in members if i != skip]
                assert reproduces(old, new, [selected[0], 1, 2] + selected[1:])
            keep_rest = [n] + list(range(1, n))
            assert reproduces(old, new, keep_rest) == (bits[0] == bits[1])


if __name__ == "__main__":
    check()
