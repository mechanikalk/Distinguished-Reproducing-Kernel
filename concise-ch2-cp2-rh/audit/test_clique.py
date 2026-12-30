#!/usr/bin/env python3
"""Check the six-point example for probe_criterion without its local blank test."""
from itertools import product
import unittest


points = "0eabfg"
e = "e"
row = {x: set() for x in points}
for clique in ("eab", "fg", "af", "bg"):
    for x in clique:
        row[x].update(clique)
live = {x for x in points if row[x]}
axis = {k: {x for x in points if row[k] == row[x] or not row[k] & row[x]} for k in points}
dirs = {x: {k for k in points if x in axis[k]} for x in points}
read = {(k, x): axis[k] & row[x] for k, x in product(points, repeat=2)}


# SharedContact, ContactPath and PathMatch in incidence/.
shared = {(a, v): {(x, u) for x in points for u in axis[x]
                   if any(axis[t] & row[v] & row[u] for t in row[a] & row[x])}
          for a, v in product(points, repeat=2)}
paths = {(a, v): {(x, u) for x, u in product(points, repeat=2)
                  if dirs[x] == dirs[u] and ((not row[x] and not row[u]) or
                      any((x, u) in shared[mid] for mid in shared[a, v]))}
         for a, v in product(points, repeat=2)}


def match(a, x, t, u, s):
    return all((t in row[i]) == (s in row[j])
               for b in points if (a, b) in paths[a, b]
               for i, j in product(points, repeat=2)
               if (x, i) in paths[a, b] and (u, j) in paths[a, b])


# ExactChange and ReturnedCell in exact/RHExactCell.lean.
changes = {(a, v) for (a, v), path in paths.items()
           if {x for x, u in path} == set(points)
           and all(any(dirs[t] <= dirs[s] and all(match(a, x, t, u, s) for x, u in path)
                       for s in points) for t in points)}


def returned(k, x, v):
    return (read[k, x] == read[k, v] and ((x in row[k]) == (k in row[v]))
            and (not row[v] or all(any(v in axis[a] and (y, a) in paths[a, v]
                                       and (a, v) in changes for a in points)
                                   for y in axis[k] & live)))


def local_failures(k):
    return {(f, i, j, r) for f, i, j, r in product(points, repeat=4)
            if not read[k, f] and not read[k, i] and returned(f, i, j)
            and k in row[r] and read[r, i] != read[r, j]}


def cross(f, k):
    """CrossReading in diagonal/RHDiagCross.lean."""
    return {(a, b, z) for a, b, z in product(axis[e], repeat=3)
            if any(read[k, t] == read[k, b] and read[e, x] == read[e, a]
                   and read[f, x] == read[f, t] and read[k, x] == read[k, z]
                   for t, x in product(axis[f], points))}


class Clique(unittest.TestCase):
    def test_return(self):
        self.assertIn(e, row[e])
        self.assertNotIn("f", row[e])
        self.assertEqual(live, set("eabfg"))
        for k in live:
            self.assertEqual(axis[k], {"0", k})
            self.assertEqual(paths[k, k], {(x, x) for x in points})
            self.assertIn((k, k), changes)
            for x in points:
                self.assertTrue(returned(k, x, k if x in row[k] else "0"))

    def test_agreement(self):
        for x, y in product(points, repeat=2):
            equalizers = {k for k in live if read[k, x] == read[k, y]}
            self.assertTrue(equalizers, (x, y))
        # For e versus the blank, neither possible witness passes the local
        # test or the uniqueness condition in exact_criterion.
        candidates = {k for k in live if read[k, e] == read[k, "0"]}
        self.assertEqual(candidates, {"f", "g"})
        self.assertNotEqual(row[e], row["0"])
        for k in candidates:
            self.assertFalse(candidates <= axis[k])
        self.assertIn(("e", "b", "e", "g"), local_failures("f"))
        self.assertIn(("e", "a", "e", "f"), local_failures("g"))

    def test_two_way_composition(self):
        references = set()
        for f, d, k in product(points, repeat=3):
            if read[e, f] or e not in row[d] or f not in row[d] or e not in row[k]:
                continue
            references.add((f, d, k))
            ck, cd = cross(f, k), cross(f, d)
            self.assertIn((e, "0", e), ck)
            for a, b, z, u, v in product(points, repeat=5):
                if (a, b, z) in ck and (e, a, u) in cd:
                    self.assertEqual((u, b, v) in ck, (e, z, v) in cd,
                                     (f, d, k, a, b, z, u, v))
        self.assertEqual(references, {(f, d, k) for f, d in ("fa", "gb") for k in "eab"})


if __name__ == "__main__":
    unittest.main()
