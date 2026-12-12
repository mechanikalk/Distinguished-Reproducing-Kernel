"""Compare the correlated tail expansion against independent full matrix entries."""

import unittest

from certify_window_tail import Window, arb, ctx, tail_data


class CrossColumnTests(unittest.TestCase):
    def test_entry_remainders(self):
        ctx.prec = 256
        for width in ("2.1", "9/4", "47/20", "5/2"):
            window = Window(width, 50)
            rows, column_bound = tail_data(window, 512)
            for m in (1, 2, 3, 10, 11, 120, 121, 512):
                leading, frequency, remainder = rows[m]
                columns = [2*m + m%2, 2*m + m%2 + 2, 16*m + m%2, 8192 + m%2]
                exact = window.block([m], columns)
                for j, n in enumerate(columns):
                    with self.subTest(width=width, m=m, n=n):
                        z = window.mode(n)[0]
                        prime_terms = sum(
                            (weight * (z*shift).sin() for _, shift, weight in window.edges),
                            arb(0),
                        )
                        second = window.x / window.pi**2 * (
                            2 * window.pi * (window.pi*z).tanh() + 4 * prime_terms
                        )
                        self.assertTrue(abs(second) <= column_bound)
                        error = exact[0, j] - leading/n - frequency*second/n**2
                        self.assertTrue(abs(error) <= remainder/n**3)


if __name__ == "__main__":
    unittest.main()
