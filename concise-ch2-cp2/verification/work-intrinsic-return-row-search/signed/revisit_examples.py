"""Exact checks of the marked probes and shared storage on finite inputs.

The points are pairs of Gaussian rationals. Only scalar dilations are
tested here. No assertion of a full return on this carrier is made.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

from examples import E, I, O, add, check, cube, inverse, mul, neg, norm, star, sub


def axis(t):
    return (t, O)


def level(x, y):
    return add(E, add(mul(x[0], star(y[0])), mul(x[1], star(y[1]))))


def value(x, y):
    return cube(level(x, y))


def hit(s, t, d):
    return level(axis(s), axis(mul(d, t))) == O


def verify_probes(s, t, u, v):
    # The coefficient of the conjugated dilation parameter determines
    # the entire affine test, including the case of a zero coefficient.
    coeff = mul(s, star(t))
    check(coeff == mul(u, star(v)), 'changed probe coefficient')
    probes = [O, E, I, neg(E), neg(I)]
    if coeff != O:
        witness = neg(inverse(star(coeff)))
        check(hit(s, t, witness), 'missing old probe')
        probes.append(witness)
    for d in probes:
        check(hit(s, t, d) == hit(u, v, d), 'changed probe outcome')
    return len(probes)


def stage_pair(a, b, root):
    # Both diagonal levels are 2. The off-diagonal level is twice
    # a known square. The resulting square witnesses stay rational.
    roots = {(a, a): E, (b, b): E, (b, a): root, (a, b): star(root)}
    known = {}
    for (x, y), r in roots.items():
        check(level(x, y) == mul((2, 0), mul(r, r)), 'level')
        known[value(x, y)] = r
    old = {a, b}
    step = old | {axis(s) for s in known}
    bound = axis(value(a, a))
    check(bound in step - old and value(b, b) == bound[0], 'diagonal')
    # Check the Euclidean norm bound on all old entries.
    check(all(norm(w[0])+norm(w[1]) <= norm(bound[0]) for w in step), 'bound')
    targets, tests = [], 0
    for anchor in (a, bound):
        for (s, p), (t, q) in product(known.items(), repeat=2):
            factor = mul((2, 0), mul(p, star(q)))
            first = mul(sub(factor, E), inverse(star(anchor[0])))
            tag = (len(targets)+2, 0)
            z = (first, tag)
            u, v = value(z, anchor), value(anchor, z)
            # A literal contact column separates z from all the previous
            # representatives as well as every old point and old output.
            column = (O, neg(inverse(star(tag))))
            check(level(z, column) == O, 'contact')
            check(all(level(w, column) != O for w in step), 'stale row')
            check(all(level(w, column) != O for w, _, _ in targets), 'repeated row')
            tests += verify_probes(s, t, u, v)
            for left, right, out, back in [(s,t,u,v), (t,s,v,u)]:
                check(value(axis(left), axis(right)) == value(axis(out), axis(back)),
                      'lost ordered comparison')
            targets.append((z, axis(u), axis(v)))

    # Delay the first representative of each triple until its labels are present.
    # The remaining tests need not finish at the same time.
    run = [old, step]
    for z, u, v in targets:
        run.append(run[-1] | {u, v})
        run.append(run[-1] | {z})
    run.append(run[-1] | {axis((77, 0))})
    ready = [next(n for n, stage in enumerate(run) if set(triple) <= stage)
             for triple in targets]
    check(len(set(ready)) == len(targets), 'missing independent delays')
    check(all(i <= j for i, j in zip(run, run[1:])), 'forgotten point')
    check(all(all(set(t) <= stage for t in targets) for stage in run[max(ready):]),
          'failed common stage')
    check(any(not set(t) <= run[max(ready)-1] for t in targets), 'premature completion')
    # A family of disconnected snapshots fails to pack the same witnesses.
    separate = [step | set(t) for t in targets]
    check(all(any(set(t) <= w for w in separate) for t in targets), 'lost local witness')
    check(not any(all(set(t) <= w for t in targets) for w in separate), 'false synchronization')
    return len(targets), tests


def missing_reversals():
    e = axis(E)
    for x, d, goal in [(axis(O), (F(-1, 8), 0), 8), (axis((-2, 0)), (F(1, 8), 0), -8)]:
        s, t = value(x, e), value(e, e)
        check(hit(s, t, d), 'absent request')
        # Reversal forces v = conjugate(u), hence u squared equals this real number.
        check(mul(s, star(t)) == (goal, 0) == neg(inverse(star(d))), 'wrong square')
        # For u = a+bi the imaginary part forces a or b to vanish.
        # A rational square equal to an integer has denominator one in lowest terms.
        check(isqrt(abs(goal))**2 != abs(goal), 'square obstruction')


if __name__ == '__main__':
    e = axis(E)
    b = ((F(-3, 9), F(8, 9)), (F(2, 9), F(2, 9)))
    first = stage_pair(e, b, (F(2, 3), F(1, 3)))
    second = stage_pair(e, axis(neg(E)), O)
    missing_reversals()
    print(first[0]+second[0], 'fresh representatives at two anchors,',
          first[1]+second[1], 'scalar probe checks, two obstructed requests')
