"""Search for target-reduction relations using chord/torus structure.

We need a relation involving Q=[k]G and known multiples of G, or a way to put Q
in the span of a factor base whose logs are known. The torus relation
P(z)+P(wz)+P(w^2 z)=O gives one equation among three points. If a target Q is
one of the three, the other two must be known multiples of G (or otherwise
known-log points). This script enumerates that exact condition.
"""
from p256lib import P, N, B, G, W, W2, add, mul, point_from_z, z_of_x, on_curve, chi, sqrt, inv


def torus_blocks_for_target(Q, known_points=None):
    """Return the two horizontal chord partners of Q, if rational.

    The partner abscissas are (-x +/- sqrt(3(4-x^2)))/2; their ordinates are
    the same y as Q. The torus description is used for the closure statement,
    while this direct formula avoids repeated square roots.
    """
    xQ, yQ = Q
    disc = (3*(4 - xQ*xQ)) % P
    if chi(disc) != 1:
        return []
    s = sqrt(disc)
    if s is None:
        return []
    u = (-xQ + s) * inv(2) % P
    v = (-xQ - s) * inv(2) % P
    return [(u, yQ), (v, yQ)]


def search_target_with_known_multiples(k, known_scalars, known=None):
    Q = mul(k)
    if known is None:
        known = {}
        for a in known_scalars:
            R = mul(a)
            known[R] = a
            known[(R[0], P - R[1])] = -a
    blocks = torus_blocks_for_target(Q, known)
    hits = []
    for block in blocks:
        others = list(block)
        matches = [(R, known[R]) for R in others if R in known]
        if len(matches) == 2:
            hits.append(([Q] + others, matches))
    return hits


if __name__ == '__main__':
    # Sanity: torus relation for random z.
    import random
    random.seed(1)
    for _ in range(10):
        z = random.randrange(1, P)
        R = point_from_z(z)
        if R is None:
            continue
        R1 = point_from_z(W*z % P)
        R2 = point_from_z(W2*z % P)
        assert R1 is not None and R2 is not None
        # same y up to sign, and one sign choice sums to O
        assert R[1] in (R1[1], P - R1[1]) and R[1] in (R2[1], P - R2[1])
        found = False
        for m in range(8):
            S = None
            for i, X in enumerate((R, R1, R2)):
                XX = X if (m >> i) & 1 else (X[0], P - X[1])
                S = add(S, XX)
            if S is None:
                found = True
        assert found
    print('torus sanity ok')
    # Search for a target Q=[k]G that lies in a torus block with two known
    # multiples [a]G, [b]G for small a,b.
    known_scalars = list(range(-200, 201))
    known = {}
    for a in known_scalars:
        R = mul(a)
        if R is None:
            continue
        known[R] = a
        known[(R[0], P - R[1])] = -a
    for k in range(1, 50):
        hits = search_target_with_known_multiples(k, known_scalars, known)
        if hits:
            print('k', k, 'hits', hits[:2])
