"""Exact coordinate checks for displacement comparisons and their traces."""
from fractions import Fraction
from examples import E, I, O, add, check, inverse, mul, neg, norm, scale, sub
from center_examples import pairing, reading
from converse_examples import UNIT, sample
from length_examples import attainable, contrast, run

ZERO = (O, O)
PROBE = (I, add(E, I))


def move(x, y, u, r):
    offset = scale(mul(r, pairing(u, y)), x)
    return tuple(add(a, b) for a, b in zip(u, offset))


def change(x, y, u, r):
    return tuple(sub(t, s) for t, s in zip(move(x, y, u, r), u))


def exchange(y, v, u, a, b, r):
    return change(a, y, u, r) == change(b, y, v, r)


def transfer(x, y, v, depth, r, turn=E):
    """Extract the successive labels by matching two actual increments."""
    if v is None:
        check(y == ZERO, 'missing contact', y)
        labels = [E]
        for _ in range(depth):
            labels.append(mul(turn, labels[-1]))
        return labels, None
    initial = change(UNIT, y, v, r)[0]
    check(initial != O, 'initial weight', v, y, r)
    weight = inverse(initial)
    u, labels = v, [E]
    for _ in range(depth):
        t = move(x, y, u, r)
        z = mul(change(UNIT, y, t, r)[0], weight)
        check(exchange(y, v, t, UNIT, (z, O), r), 'forward', v, t)
        check(not exchange(y, v, t, UNIT, (add(E, z), O), r), 'altered output', v, t)
        u = scale(turn, t)
        labels.append(mul(turn, z))
        check(exchange(y, v, u, UNIT, (labels[-1], O), r), 'next input', u)
    return labels, u


def traces(labels, turn, x, y):
    q = labels[1]
    t, n = 2*q[0], norm(q)
    check(t == contrast(scale(turn, (E,) + x), (E,) + y), 'length coefficient', x, y)
    values = [2*z[0] for z in labels]
    for u, v, w in zip(values, values[1:], values[2:]):
        check(n*u + w == t*v, 'trace recurrence', values, t, n)
    check(values[-1] == run(t, n, len(labels) - 1), 'terminal trace', labels)
    return values[-1]


def trials():
    points = sample()
    totals = paths = zeros = early = recurrences = 0
    for direct, target in ((True, neg(E)), (False, E)):
        depth = len(attainable(points, target)) - 1
        for y in points:
            contacts = [v for v in points if pairing(v, y) == target] or [None]
            for original in points:
                x = original if direct else scale(neg(E), original)
                expected = reading(original, y, direct)
                for v in contacts:
                    labels, u = transfer(x, y, v, depth, E)
                    paths += v is not None
                    z = labels[-1]
                    if v is not None:
                        check(exchange(y, v, u, PROBE, scale(z, PROBE), E), 'plane input', v)
                        if not direct:
                            if z == O:
                                check(exchange(y, v, u, UNIT, ZERO, E), 'zero branch')
                                check(not exchange(y, v, u, ZERO, UNIT, E), 'no division by zero')
                            else:
                                check(exchange(y, v, u, (inverse(z), O), UNIT, E), 'reverse')
                    check((z if direct else inverse(z)) == expected, 'cell', original, y, v)
                totals += 1
                zeros += expected == O
                early += (labels[-2] if direct else inverse(labels[-2])) != expected
                first = traces(labels, E, x, y)
                rotated, _ = transfer(x, y, contacts[0], depth, E, I)
                second = traces(rotated, I, x, y)
                recurrences += 2*(depth - 1)
                check((Fraction(first, 2), Fraction(second, 2)) == z, 'two readings', x, y)
                for r in (neg(E), (2, 0)):
                    scaled, _ = transfer(x, y, contacts[0], depth, r)
                    output = scaled[-1] if direct else inverse(scaled[-1])
                    check(output == reading(scale(r, original), y, direct), 'rescaled response', r)
                if y != ZERO:
                    v = contacts[0]
                    check(move(x, y, v, O) == v and exchange(y, v, v, UNIT, UNIT, O)
                          and exchange(y, v, v, UNIT, PROBE, O), 'stationary exception')
    print(totals, 'ordered cells on both faces,', paths, 'contact paths,', zeros, 'zero outputs')
    print(recurrences, 'trace equations,', early, 'changed cells one cut early')


if __name__ == '__main__':
    trials()
