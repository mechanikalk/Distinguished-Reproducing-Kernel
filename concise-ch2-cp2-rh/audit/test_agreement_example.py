#!/usr/bin/env python3
"""Finite checks for AGREEMENT-EXAMPLE.md, independent of Lean and other audits."""
from itertools import product
import unittest


# F4 elements 0, 1, w, w^2, with XOR as addition. Point gR has index 3R+g.
# The ray labels, in order, are E, the four S_c, then the sixteen T_ij.
def entry(r, s):
    r, s = sorted((r, s))
    if r == 0:
        return int(s == 0 or s >= 5)
    if r < 5:
        return 1 if s < 5 else (r - 1) ^ ((s - 5) % 4)
    return 1 ^ ((r - 5) // 4) ^ ((s - 5) // 4)


def contact(x, y):
    if not x or not y:
        return False
    r, i = divmod(x - 1, 3)
    s, j = divmod(y - 1, 3)
    m = entry(r, s)
    return bool(m and (i + j + m - 1) % 3 == 0)


pts = range(64)
e = 1
row = [{y for y in pts if contact(x, y)} for x in pts]
live = {x for x in pts if row[x]}
axis = [{x for x in pts if row[k] == row[x] or not row[k] & row[x]} for k in pts]
dirs = [{k for k in pts if x in axis[k]} for x in pts]
read = [[row[x] & axis[k] for x in pts] for k in pts]


class AgreementExample(unittest.TestCase):
    def test_geometry(self):
        self.assertEqual(len(set(map(frozenset, row))), 64)
        self.assertEqual(live, set(range(1, 64)))
        self.assertIn(e, row[e])
        self.assertNotIn(0, row[e])
        self.assertIn(3, row[2])
        self.assertNotIn(2, row[2])
        for x, y in product(pts, repeat=2):
            agree = {k for k in pts if read[k][x] == read[k][y]}
            self.assertTrue(agree & live, (x, y))
            self.assertEqual(row[x] == row[y], x in axis[y] and y in agree)
        eq = {k for k in pts if read[k][e] == read[k][2]}
        self.assertEqual(eq, set(range(4, 16)))
        self.assertFalse(any(eq <= axis[k] for k in eq & live))

    def test_exact_return(self):
        # All live intermediate pairs in a two-step path must be in pairs.
        # A probe P(a,v,a,v) at live a forces dirs[a]=dirs[v], hence is covered.
        pairs = {(x, u) for x in live for u in axis[x] & live}
        self.assertEqual(pairs, {(a, v) for a in live for v in pts if dirs[a] == dirs[v]})
        self.assertEqual(len(pairs), 189)
        shared = {(a, v): {(x, u) for x, u in pairs if
                  any(axis[t] & row[v] & row[u] for t in row[a] & row[x])} for a, v in pairs}
        paths = {}
        for av in pairs:
            outputs = [set() for _ in pts]
            outputs[0].add(0)
            for mid in shared[av]:
                for x, u in shared[mid]:
                    if dirs[x] == dirs[u]:
                        outputs[x].add(u)
            self.assertTrue(all(len(out) == 1 for out in outputs))
            paths[av] = tuple(next(iter(out)) for out in outputs)
        for (a, v), p in paths.items():
            self.assertEqual(p[a], v)
            self.assertEqual(set(p), set(pts))
            probes = [b for (i, j), b in paths.items() if i == a and b[i] == j]
            self.assertEqual(len(probes), 3)
            # Use the inverse image of t as the witness s. Test all PathMatch probes.
            for s, t in enumerate(p):
                self.assertLessEqual(dirs[t], dirs[s])
                for b in probes:
                    self.assertTrue(all((t in row[b[x]]) == (s in row[b[p[x]]]) for x in pts))
        # The only dependence on the extra contact witnesses in ReturnedCell
        # and the live-row quantifier is through liveness.
        repeated = {(y, v) for (a, v), p in paths.items() for y in live if p[y] == a}
        for k, x in product(live, pts):
            self.assertTrue(any(read[k][x] == read[k][v] and ((x in row[k]) == (k in row[v]))
                                and (v not in live or all((y, v) in repeated for y in axis[k] & live))
                                for v in pts), (k, x))

    def test_composition(self):
        # All possible e-axis readings of a point along k, allowing multiple values.
        values = {k: [{a for a in axis[e] if read[k][a] == read[k][x]} for x in pts]
                  for k in row[e]}
        def cross(f, k):
            return {(a, b, z) for t, x in product(axis[f], pts) if read[f][t] == read[f][x]
                    for a, b, z in product(values[e][x], values[k][t], values[k][x])}
        cases = 0
        for f in live:
            if row[f] & axis[e]:
                continue
            readings = {k: cross(f, k) for k in row[e]}
            for d in row[e] & row[f]:
                cd = readings[d]
                self.assertTrue(all((e, z, v) in cd for z, v in product(axis[e], repeat=2)))
                for ck in readings.values():
                    cases += 1
                    for a, b, z in ck:
                        for u in axis[e]:
                            if (e, a, u) in cd:
                                for v in axis[e]:
                                    if (u, b, v) in ck:
                                        self.assertIn((e, z, v), cd)
        self.assertEqual(cases, 816)

        # The strengthened reverse implication fails even for k=d=T_01.
        # Here f=S_0, a=z=v=e and b=u=0.
        f, d = 4, 19
        self.assertFalse(row[f] & axis[e])
        self.assertIn(d, row[e] & row[f])
        cd = cross(f, d)
        self.assertIn((e, 0, e), cd)
        self.assertIn((e, e, 0), cd)
        self.assertIn((e, e, e), cd)
        self.assertNotIn((0, 0, e), cd)
        # Also k=e, with a=z=u=e and b=v=0.
        ce = cross(f, e)
        self.assertIn((e, 0, e), ce)
        self.assertNotIn((e, 0, 0), ce)


if __name__ == '__main__':
    unittest.main()
