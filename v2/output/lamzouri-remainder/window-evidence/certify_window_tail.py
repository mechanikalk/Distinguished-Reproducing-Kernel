"""Certify an arithmetic window using two explicit cross-column terms per parity."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from flint import arb, arb_mat, ctx


ARCHIVE = Path(__file__).resolve().parents[4] / "papers/riemann-hypothesis/scripts"
sys.path.insert(0, str(ARCHIVE))
from certify_remainder_x1 import ldl_positive
from certify_width_transport import Window


def tail_data(window, low_modes):
    """Return the two row vectors, the uniform column bound, and the remainder constants."""
    width, pi = window.x, window.pi
    prime_weight = sum((weight for _, _, weight in window.edges), arb(0))
    exp_sum = (-width / 2).exp() / (1 - (-width).exp())
    column_bound = width * (2 * pi + 4 * prime_weight) / pi**2
    rows = {}
    for m in range(1, low_modes + 1):
        frequency, _, _, a_plus, a_minus, e_plus, e_minus, _ = window.mode(m)
        endpoint = a_plus * e_minus + a_minus * e_plus
        remainder = (width / pi)**3 * (
            ((4 * pi + 8 * prime_weight) * frequency**2 + 4 * frequency * exp_sum) / width
            + abs(endpoint) / 4
        )
        rows[m] = (window.leading_row(m)[0], frequency, remainder)
    return rows, column_bound


def certify(width, low_modes, last_column, terms, bits, margin):
    if low_modes < 2 or last_column < 2 * low_modes or terms < 1 or bits < 64:
        raise ValueError("Invalid mode split, Gamma truncation or working precision")
    ctx.prec = bits
    window = Window(width, terms)
    delta = arb(margin)
    first_high = window.weight(low_modes + 1)
    first_omitted = window.weight(last_column + 1)
    if not (delta > 0 and first_high > 0 and first_omitted > 0):
        raise ArithmeticError("Positive margin and high-mode weights are required")
    tail_rows, column_bound = tail_data(window, low_modes)
    first_factor = 3 / (last_column * first_omitted)
    second_factor = column_bound**2 / (last_column**3 * first_omitted)
    pivots = []
    scalar_errors = []
    for parity in (1, 0):
        rows = list(range(1 if parity else 2, low_modes + 1, 2))
        columns = [n for n in range(low_modes + 1, last_column + 1) if n % 2 == parity]
        schur = window.block(rows, rows)
        for offset in range(0, len(columns), 512):
            batch = columns[offset:offset + 512]
            block = window.block(rows, batch)
            weighted = arb_mat(len(rows), len(batch))
            for j, n in enumerate(batch):
                inverse_weight = 1 / window.weight(n)
                for i in range(len(rows)):
                    weighted[i, j] = block[i, j] * inverse_weight
            schur -= weighted * block.transpose()

        # The remaining scalar loss is quadratic in the O(n^-3) entry remainder.
        sum_squares = sum((tail_rows[m][2]**2 for m in rows), arb(0))
        error = (3 * sum_squares / (5 * last_column**5 * first_omitted)).upper()
        scalar_errors.append(str(error))
        for i, m in enumerate(rows):
            first_m, frequency_m, _ = tail_rows[m]
            for j, n in enumerate(rows):
                first_n, frequency_n, _ = tail_rows[n]
                schur[i, j] -= first_factor * first_m * first_n + second_factor * frequency_m * frequency_n
            schur[i, i] -= error + delta
        pivots.extend(ldl_positive(schur))
        print(f"Width {width}, parity {parity}: {len(rows)} positive pivots", flush=True)

    sources = [Path(__file__), ARCHIVE / "certify_width_transport.py", ARCHIVE / "certify_remainder_x1.py"]
    return {
        "width": width, "low_modes": low_modes, "last_column": last_column,
        "gamma_terms": terms, "precision_bits": bits, "schur_margin": margin,
        "visible_norms": [norm for norm, _, _ in window.edges],
        "first_high_mode_weight": str(first_high), "first_omitted_weight": str(first_omitted),
        "scalar_error_upper_by_parity_odd_even": scalar_errors,
        "minimum_pivot_lower": str(min(p.lower() for p in pivots)),
        "positive_pivots_odd_then_even": [str(p) for p in pivots],
        "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", required=True)
    parser.add_argument("--low-modes", type=int, required=True)
    parser.add_argument("--last-column", type=int, required=True)
    parser.add_argument("--terms", type=int, default=48)
    parser.add_argument("--bits", type=int, required=True)
    parser.add_argument("--margin", required=True)
    parser.add_argument("--json", type=Path, required=True)
    args = parser.parse_args()
    result = certify(args.width, args.low_modes, args.last_column, args.terms, args.bits, args.margin)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
