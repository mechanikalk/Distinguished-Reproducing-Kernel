"""Finite examples for the tutorial. No Lean proof uses these enumerations."""
from itertools import product
from pathlib import Path
import unittest


def columns(q):
    return tuple(zip(*q))


def equal_rows(q):
    return tuple(tuple(row == other for other in q) for row in q)


def reads(q, r, s):
    return tuple(tuple(any(row == q[i] and s[i][y] for i in range(len(q)))
                       for y in range(len(q))) for row in r)


def return_cells(q, records):
    return tuple(tuple(any(records[k] & records[z] and q[t][z] for z in range(len(q)))
                       for t in range(len(q))) for k in range(len(q)))


class Examples(unittest.TestCase):
    q = ((0, 1, 0), (1, 0, 1), (0, 1, 0))

    def test_narrated_tables(self):
        # Check the circles as printed in the script, including the hidden strip.
        script = (Path(__file__).resolve().parent / 'tutorial/script.md').read_text()
        marks = {'○': 0, '●': 1}
        boards = []
        for section in script.split('\n\n'):
            if not section.startswith('|'):
                continue
            lines = section.splitlines()
            labels = [s.strip() for s in lines[0].split('|')[2:-1]]
            self.assertEqual(labels, list('ABCO'[:len(labels)]))
            rows = [line.split('|')[1:-1] for line in lines[2:]]
            self.assertEqual([row[0].strip() for row in rows], ['?'] if len(rows) == 1 else labels)
            boards.append(tuple(tuple(marks[cell.strip()] for cell in row[1:]) for row in rows))
        strip, q, r, extended, agreement = boards
        self.assertEqual(q, self.q)
        self.assertEqual([name for name, row in zip('ABC', q) if row == strip[0]], ['A', 'C'])
        self.assertEqual(extended, tuple(row + (0,) for row in q) + ((0, 0, 0, 0),))
        for table, derived in ((q, r), (extended, agreement)):
            self.assertEqual(derived, equal_rows(table))
            self.assertEqual(reads(table, derived, derived), table)
        # Two indistinguishable no answers have different witness sets.
        self.assertEqual([i for i, row in enumerate(extended) if row == agreement[0]], [1])
        self.assertFalse(agreement[1][0])
        self.assertNotIn(agreement[3], extended)
        # In the last scene both strips cross at Q(B,A).
        self.assertEqual(r[0], q[1])
        self.assertEqual(columns(r)[1], columns(q)[0])
        self.assertTrue(r[0][0] == q[1][0] == r[1][1] == q[0][1] == 1)

    def test_shared_record_equivalence(self):
        # Exhaust all binary tables on three names and all assignments
        # of three possible records to each name, including empty sets.
        assignments = list(product(range(8), repeat=3))
        totals = 0
        for q in product(range(8), repeat=3):
            cols = tuple(sum(((row >> i) & 1) << k for k, row in enumerate(q)) for i in range(3))
            for h in assignments:
                returned = [0, 0, 0]
                agree = True
                for k in range(3):
                    for z in range(3):
                        if h[k] & h[z]:
                            agree &= q[k] == q[z]
                            returned[k] |= cols[z]
                cover = all(not row or records for row, records in zip(q, h))
                self.assertEqual(q == tuple(returned), q == cols and cover and agree, (q, h))
                totals += 1
        self.assertEqual(totals, 262144)

    def test_single_wrong_answer(self):
        # A and C can share a record. Giving it to B turns a no at (A,A) into a yes.
        self.assertEqual(return_cells(self.q, (1, 2, 1)), self.q)
        self.assertFalse(self.q[0][0])
        self.assertTrue(return_cells(self.q, (1, 1, 1))[0][0])
        self.assertNotEqual(return_cells(self.q, (1, 0, 1)), self.q)

    def test_blank(self):
        self.assertEqual(reads(self.q, equal_rows(self.q), equal_rows(self.q)), self.q)
        q = tuple(row + (0,) for row in self.q) + ((0, 0, 0, 0),)
        r = equal_rows(q)
        self.assertNotIn(r[-1], q)
        # A missing row in the middle can still leave the final table unchanged.
        self.assertEqual(reads(q, r, r), q)

    def test_copying_questions(self):
        q = self.q
        r = equal_rows(q)
        # The answer on Q is fixed to r. Try every answer table on r.
        legal = []
        for candidate in product(product((0, 1), repeat=3), repeat=3):
            if all(candidate[x][y] == r[x][t] for x, y, t in product(range(3), repeat=3)
                   if columns(r)[y] == columns(q)[t]):
                legal.append(candidate)
        self.assertEqual(legal, [reads(q, r, r)])


if __name__ == '__main__':
    unittest.main()
