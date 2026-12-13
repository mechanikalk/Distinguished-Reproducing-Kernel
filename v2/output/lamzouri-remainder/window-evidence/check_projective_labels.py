"""Exhaust projective Frobenius cycles at 3^r, 1 <= r <= 7.

Run with python3 -B check_projective_labels.py (Python 3.8 or later).
The field and group orders are from NIST SP 800-186, section 3.2.1.3.
A pair (a,b) represents a+b*delta, where delta^2=-3.
"""

from collections import Counter


P = 115792089210356248762697446949407573530086143415290314195533631308867097853951
N = 115792089210356248762697446949407573529996955224135760342422259061068512044369
T = P + 1 - N
D = 4*P - T*T
G27 = (5, 1)
L27 = (13, 4)


def mul(z, w, q):
    a, b = z
    c, d = w
    return (a*c - 3*b*d) % q, (b*c + a*d) % q


def norm(w, q):
    a, b = w
    return (a*a + 3*b*b) % q


def phase(w, q):
    """w / conjugate(w), for a unit w."""
    z = mul(w, w, q)
    inv = pow(norm(w, q), -1, q)
    return z[0]*inv % q, z[1]*inv % q


def multiplier(q):
    assert D % 9 == 3
    s, = (s for s in range(1, q, 3) if (s*s - D//3) % q == 0)
    half = pow(2, -1, q)
    pi = (T*half % q, -s*half % q)
    assert norm(pi, q) == P % q
    lam = phase(pi, q)
    assert mul(lam, (pi[0], -pi[1]), q) == pi
    assert norm(lam, q) == 1 and lam[0] % 3 == 1
    if q >= 27:
        assert (lam[0] % 27, lam[1] % 27) == L27
    return lam


def table27():
    """Enumerate the 18 orbit indices and three positions at modulus 27."""
    table = {}
    g = (1, 0)
    for i in range(18):
        z = g
        for j in range(3):
            assert z not in table and norm(z, 27) == 1
            table[z] = (i, j)
            z = mul(L27, z, 27)
        assert z == g
        g = mul(G27, g, 27)
    assert g == (1, 0)
    assert set(table) == {(a, b) for a in range(27) for b in range(27)
                          if norm((a, b), 27) == 1}
    return table


def normalize(w, q):
    a, b = w
    if a % 3:
        return 1, b*pow(a, -1, q) % q
    assert b % 3
    return a*pow(b, -1, q) % q, 1


def projective_phase(w):
    """Use only with r >= 4 so that a/3 in the second chart is known mod 27."""
    a, b = w
    if a % 3:
        return phase(w, 27)
    # w = delta * (b - (a/3)*delta). Conjugating delta changes the sign.
    u, v = phase((b, -(a//3)), 27)
    return -u % 27, -v % 27


def check():
    table = table27()
    previous = None
    print("r | size | cycles [1:b], [a:1] | lengths [1:b], [a:1] | distinct i")
    for r in range(1, 8):
        q = 3**r
        lam = multiplier(q)
        first = {(1, b) for b in range(q)}
        second = {(a, 1) for a in range(0, q, 3)}
        points = first | second
        assert len(points) == 4*(q//3)
        assert all(normalize(w, q) == w for w in points)
        perm = {w: normalize(mul(lam, w, q), q) for w in points}
        assert set(perm.values()) == points
        assert all((w in first) == (v in first) for w, v in perm.items())
        if previous is not None:
            # A child projects onto one parent and the actions commute.
            def drop(w):
                return w[0] % (q//3), w[1] % (q//3)

            assert Counter(map(drop, points)) == Counter({w: 3 for w in previous})
            assert all(drop(v) == previous[drop(w)] for w, v in perm.items())
        previous = perm

        if r >= 4:
            labels = {w: table[projective_phase(w)] for w in points}
            for w, v in perm.items():
                i, j = labels[w]
                assert i % 2 == int(w in second)
                assert labels[v] == (i, (j+2) % 3)
                assert projective_phase(mul(lam, w, q)) == projective_phase(v)

        cycles = [0, 0]
        lengths = (3**max(1, r-2), 1 if r == 1 else 3**max(1, r-3))
        seen_indices = set()
        unseen = points.copy()
        while unseen:
            start = next(iter(unseen))
            x = start
            chart = int(x in second)
            length = 0
            while x in unseen:
                unseen.remove(x)
                if r >= 4:
                    assert labels[x][0] == labels[start][0]
                length += 1
                x = perm[x]
            assert x == start and length == lengths[chart]
            cycles[chart] += 1
            if r >= 4:
                i = labels[start][0]
                assert i not in seen_indices
                seen_indices.add(i)
        assert tuple(cycles) == ((1, 1), (3, 1), (9, 3), (9, 9))[min(r, 4)-1]
        if r >= 4:
            assert seen_indices == set(range(18))
        print(f"{r} | {len(points)} | {tuple(cycles)} | {lengths} | "
              f"{len(seen_indices) if r >= 4 else 'insufficient precision'}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    check()
