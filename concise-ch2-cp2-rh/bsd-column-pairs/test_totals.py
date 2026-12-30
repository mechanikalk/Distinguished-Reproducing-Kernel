"""Check omission and the earlier-endpoint estimate on the original coefficient."""
from functools import lru_cache
from itertools import accumulate
import unittest

from test_residues import general


def total(values):
    return tuple(accumulate(accumulate(values)))


def stride(values, step):
    return total(values[n // step] if n % step == 0 else 0 for n in range(len(values)))


def divisor(row):
    nxt = [0] * len(row)
    for d in range(1, len(row)):
        for j in range(d, len(row), d):
            nxt[j] += row[d]
    return tuple(nxt)


@lru_cache(None)
def omitted_layers(b, p, end):
    # Remove the multiples at depth zero, then repeat the divisor scan.
    row = tuple(x if n % p else 0
                for n, x in enumerate(general["coefficients"](0, b)[:end+1]))
    seq = [total(row)]
    for _ in range(4):
        row = divisor(row)
        seq.append(total(row))
    return seq


class Totals(unittest.TestCase):
    def test_moving_prime_change(self):
        end = 330
        primes = [p for p in general["PRIMES"] if p <= end]
        for b in (8, -7):
            h = general["omitted"](0, b)
            rows = [row[:end+1] for row in general["layers"](0, b)]
            for k, row in enumerate(rows):
                fixed = total(row)
                for p in primes:
                    if not h % p:
                        continue
                    a = rows[0][p]
                    self.assertEqual(row[p], a+k)
                    first, second = stride(row, p), stride(row, p*p)
                    after = omitted_layers(b, p, end)[k]
                    self.assertEqual(after, tuple(x - a*y + p*z
                                                  for x, y, z in zip(fixed, first, second)))
                    self.assertEqual(fixed[:p], after[:p])
                    self.assertEqual(fixed[p] - after[p], a)
                for m in (1, 2, 5):
                    radius = 0
                    successful = 0
                    for n in range(1, end+1):
                        # Choose a new prime at this endpoint, with n/p near one.
                        p = next((p for p in reversed(primes) if p <= n and h % p), None)
                        if p and radius * (abs(rows[0][p])+1) <= p:
                            y = omitted_layers(b, p, end)[k][n]
                            self.assertLessEqual(m*abs(fixed[n]-y), n*n)
                            successful += 1
                        # Only now let the current endpoint enter the radius.
                        radius = max(radius, (m*abs(fixed[n]) + n*n-1)//(n*n))
                    if k <= 1:
                        self.assertGreater(successful, 100)

    def test_two_positions_same_output(self):
        # Two existing marks on y²=x³+8. Their residue cells differ.
        p, b, end = 7, 8, 330
        grid = {1 + x + p*y for x in range(p) for y in range(p)
                if general["error"](0, b, x, y) % p == 0}
        marks = (1 + (-7 * pow(4, -1, p)) % p + p*((13 * pow(8, -1, p)) % p),
                 1 + (-2) % p)
        self.assertEqual(marks, (43, 6))
        self.assertEqual([sum(grid - {mark}) for mark in marks], [192, 229])
        self.assertEqual(tuple(row[7] for row in general["layers"](0, b)), (-4, -3, -2, -1, 0))
        self.assertTrue(set(marks) <= grid)
        row = next(layer for i, layer in enumerate(general["layers"](0, b)) if i == 1)[:end+1]
        first, second = stride(row, p), stride(row, p*p)
        for mark in marks:
            left = len(grid - {mark})
            inferred = p-left-1
            self.assertEqual(inferred, general["coefficients"](0, b)[p])
            out = tuple(x - inferred*y + p*z for x, y, z in zip(total(row), first, second))
            self.assertEqual(out, omitted_layers(b, p, end)[1])
            self.assertEqual([(total(row)[n], out[n]) for n in (7, 20, 49, 100)],
                             [(24, 28), (94, 178), (3, 610), (-777, 1364)])


if __name__ == "__main__":
    unittest.main()
