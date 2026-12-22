"""Exact arithmetic cross-checks outside Lean and negative audit tests."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_exchange as check


def counts():
    # Compare adjacent measured components at the critical observation.
    q = s = F(1, 2)
    values = (s**3, 3*q*s*s, 3*q*q*s, q**3)
    reports = [tuple(range(j + 1)) for j in range(len(values))]
    marks = []
    for j, (left, right) in enumerate(zip(values[:-1], values[1:], strict=True)):
        size = len(reports[j])*s*right/(q*left)
        assert size.denominator == 1
        marks.append(tuple(range(size.numerator)))
    # Count the destination and mark for one fixed source.
    def rectangle(dest, tag):
        return len({(a, b) for a in dest for b in tag})
    rates = [(rectangle(reports[j+1], tag), rectangle(reports[j], tag))
             for j, tag in enumerate(marks)]
    return tuple(map(len, reports)), tuple(map(len, marks)), rates


def output(weights, rates):
    y = [0] * len(weights)
    for j, (up, down) in enumerate(rates):
        delta = weights[j] - weights[j+1]
        y[j] += up * delta
        y[j+1] -= down * delta
    return tuple(y)


def inner(left, right):
    sizes, _, _ = counts()
    return sum(w*x.conjugate()*y for w, x, y in zip(sizes, left, right, strict=True))


def coordinates(a, b, c, d):
    return a, a + b/3, a + (2*b+c)/3, a+b+c+d


def flux(coeff):
    nxt = (*coeff[1:], 0)
    return tuple((j+2)*(j*a - (j+1)*nxt[j]) for j, a in enumerate(coeff))


class MeasurementTests(unittest.TestCase):
    def test_counts(self):
        sizes, marks, rates = counts()
        self.assertEqual(sizes, (1, 2, 3, 4))
        self.assertEqual(marks, (3, 2, 1))
        self.assertEqual(rates, [(6, 3), (6, 4), (4, 3)])
        for j, (up, down) in enumerate(rates):
            self.assertEqual(sizes[j]*up, sizes[j+1]*down)
            self.assertEqual(marks[j], sum(1 for i in range(3-j)))

    def test_step_identification(self):
        _, _, rates = counts()
        for i in range(3):
            step = tuple(int(j <= i) for j in range(4))
            y = output(step, rates)
            self.assertEqual((y[i], -y[i+1]), rates[i])
            self.assertTrue(all(v == 0 for j, v in enumerate(y) if j not in (i, i+1)))

    def test_secants(self):
        for s, t in [(F(3, 7), F(5, 6)), (1, 1), (0, 0), (0, 1)]:
            for j in range(1, 4):
                factor = sum(s**a*t**(j-1-a) for a in range(j))
                self.assertEqual((s-t)*factor, s**j - t**j)

    def test_intertwining(self):
        _, _, rates = counts()
        cases = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        cases.extend([(0, 0, 0, 0), (1, -3, F(5, 9), F(-4, 5))])
        for coeff in cases:
            coeff = tuple(map(F, coeff))
            self.assertEqual(output(coordinates(*coeff), rates), coordinates(*flux(coeff)))

    def test_response_profiles(self):
        sizes, _, rates = counts()
        profiles = []
        for n in sizes:
            label = n*n - 1
            coeff = [F(1)]
            for j in range(3):
                coeff.append(coeff[-1] * F(j*(j+2)-label, (j+1)*(j+2)))
            v = coordinates(*coeff)
            self.assertEqual(output(v, rates), tuple(label*a for a in v))
            profiles.append(v)
        self.assertEqual(len({v[1] for v in profiles}), 4)
        norms = (10, F(5, 2), F(70, 27), F(35, 4))
        for i, x in enumerate(profiles):
            for j, y in enumerate(profiles):
                self.assertEqual(inner(x, y), norms[i] if i == j else 0)

    def test_hermitian_form_and_flat_inputs(self):
        # Gaussian integers here use small, exactly representable components.
        sizes, _, rates = counts()
        rows = [(0, 0, 0, 0), (1j,)*4, (1+1j, 2-1j, 0, -4), (3, 0, 1j, -1j)]
        for x in rows:
            image = output(x, rates)
            for y in rows:
                self.assertEqual(inner(x, output(y, rates)), inner(image, y))
            total = 0
            for j, (up, _) in enumerate(rates):
                dx = x[j] - x[j+1]
                total += sizes[j]*up*(dx.conjugate()*dx)
            self.assertEqual(inner(x, image), total)
            self.assertEqual(total == 0, len(set(x)) == 1)

    def test_balance_alone_leaves_scale_free(self):
        sizes, _, rates = counts()
        scaled = [(2*u, 2*d) for u, d in rates]
        for j, (up, down) in enumerate(scaled):
            self.assertEqual(sizes[j]*up, sizes[j+1]*down)
        step = (1, 0, 0, 0)
        self.assertNotEqual(output(step, rates), output(step, scaled))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "exchange rule"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_no_assumed_response(self):
        for name, target in [("TransferTest", "SecantFactors"), ("ReportRectangle", "FluxAction"),
                             ("ExchangeMode", "ZLabel"), ("particle_report_rates", "ContractionLaw"),
                             ("ExchangeAction", "ReportRates"), ("particle_intertwine", "RadialMode")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Circular|fixes the rates|mode information"):
                check.selection(data)

    def test_required_steps(self):
        for name, target in [("particle_intertwine", "particle_flux_differences"),
                             ("particle_transfer_test", "particle_transfer_critical"),
                             ("particle_report_rates", "particle_rectangle"),
                             ("particle_report_edge", "particle_hermitian"),
                             ("particle_full_form", "particle_pairing_edges"),
                             ("particle_exchange_return", "particle_exchange_spectrum")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
