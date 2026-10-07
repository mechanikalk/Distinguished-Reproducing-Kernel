#!/usr/bin/env python3
"""Exact examples for the symmetric candidate packets in complex dimensions 1..6.

Both signed chart kernels are tested.  In dimension two the return is the
existing determinant-carried successor.  In larger dimensions the rank-two
matrix is a proposed extension whose kernel defect is calculated, not a
claim that every DRK successor has this form.  The stabilizer tests retain
the anchor, determinant phase, and every one of the three content sections.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, mul, neg, scale
from check_carried_anchor_transport import apply_matrix, pair_generator, second_tangent
from check_matrix_examples import dagger, encode, identity, matmul, points, power, total


ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "papers/no-free-parameters/verification/symmetric-candidates-results.json"


def basis(n, j):
    return [ONE if i == j else ZERO for i in range(n)]


def kernel(compact, z, w):
    overlap = total(mul(a, conj(b)) for a, b in zip(z, w))
    base = add(ONE, overlap if compact else neg(overlap))
    return power(base, len(z) + 1 if compact else -(len(z) + 1))


def run():
    rows = []
    section_checks = kernel_checks = cycle_checks = 0
    for n in range(1, 7):
        anchor = basis(n, 0)
        labels = [[scale(c, x) for x in anchor]
                  for c in (Fraction(0), Fraction(1, 2), Fraction(-1, 2))]
        assert all(total(mul(x, conj(x)) for x in w)[0] < 1 for w in labels)
        for compact in (False, True):
            row = {
                "geometry": f"{'CP' if compact else 'CH'}{n}",
                "complex_dimension": n,
                "kernel_exponent": n + 1,
                "determinant_phase": "1",
                "anchor": "e0",
                "content_labels": ["0", "e0/2", "-e0/2"],
                "determinant_contraction_grade": n - 1,
                "universal_DRK_admission_proved": False,
            }
            if n == 1:
                row["status"] = "No nonzero complex-orthogonal vector to the unit anchor."
            elif n == 2:
                mu = second_tangent(anchor, ONE)
                q = pair_generator(anchor, mu)
                assert mu == basis(2, 1)
                assert apply_matrix(q, anchor) == [neg(x) for x in mu]
                assert determinant(q) == ONE
                assert matmul(dagger(q), q) == identity(2)
                assert matmul(q, q) == [[neg(x) for x in r] for r in identity(2)]
                current_anchor, current_labels = anchor, labels
                history = []
                for step in range(4):
                    regenerated = pair_generator(current_anchor,
                                                  second_tangent(current_anchor, ONE))
                    assert regenerated == q
                    history.append([encode(x) for x in current_anchor])
                    for z in points(n):
                        for w in points(n):
                            assert kernel(compact, apply_matrix(q, z), apply_matrix(q, w)) == kernel(compact, z, w)
                            kernel_checks += 1
                        for w in current_labels:
                            assert kernel(compact, apply_matrix(dagger(q), z), w) == kernel(compact, z, apply_matrix(q, w))
                            section_checks += 1
                    current_anchor = apply_matrix(q, current_anchor)
                    current_labels = [apply_matrix(q, w) for w in current_labels]
                    cycle_checks += 1
                assert current_anchor == anchor and current_labels == labels
                row.update({
                    "status": "Existing CH2/CP2 algebraic successor: exact kernel and common section transport; four-cycle.",
                    "successor_direction": "-e1",
                    "phase_derivative": "-i e1",
                    "anchor_cycle": history,
                    "constructor_admission": "Proved in IntrinsicPhaseSuccessor, separately from universal realization.",
                })
            else:
                u = identity(n)
                u[1][1] = u[2][2] = neg(ONE)
                assert determinant(u) == ONE
                assert matmul(dagger(u), u) == identity(n)
                assert apply_matrix(u, anchor) == anchor
                assert [apply_matrix(u, w) for w in labels] == labels
                transverse = basis(n, 1)
                assert apply_matrix(u, transverse) == [neg(x) for x in transverse]
                for z in points(n):
                    for w in points(n):
                        assert kernel(compact, apply_matrix(u, z), apply_matrix(u, w)) == kernel(compact, z, w)
                        kernel_checks += 1
                    for w in labels:
                        assert kernel(compact, apply_matrix(dagger(u), z), w) == kernel(compact, z, w)
                        section_checks += 1
                q = pair_generator(anchor, transverse)
                assert matmul(matmul(u, q), dagger(u)) == [[neg(x) for x in r] for r in q]
                z = [scale(Fraction(1, 2), x) for x in basis(n, 2)]
                before = kernel(compact, z, z)
                after = kernel(compact, apply_matrix(q, z), apply_matrix(q, z))
                assert after == ONE and before != after
                expected = Fraction(5, 4) ** (n + 1) if compact else Fraction(4, 3) ** (n + 1)
                assert before == (expected, Fraction(0))
                row.update({
                    "status": "Complete packet fixed by determinant-one stabilizer; chosen transverse vector moved. Pair-return trial has kernel defect.",
                    "stabilizer": "diag(1,-1,-1,1,...,1)",
                    "trial_pair_generator": "e0 e1^dagger - e1 e0^dagger",
                    "defect_probe": "z=w=e2/2",
                    "maintained_kernel_at_probe": str(before[0]),
                    "trial_returned_kernel_at_probe": str(after[0]),
                    "scope": "Rejects this trial and an equivariant nonzero transverse output of this fixed input; not all unspecified successors.",
                })
            rows.append(row)
    return {
        "arithmetic": "Exact Gaussian rationals; no rescaling or floating point.",
        "scope": "Concrete signed complex candidate packets and return tests. Other rank-one families are separate geometric candidates; no universal DRK admission is asserted.",
        "rows": rows,
        "kernel_pair_checks": kernel_checks,
        "section_value_checks": section_checks,
        "recursive_steps_checked": cycle_checks,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.write:
        OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    else:
        assert json.loads(OUTPUT.read_text()) == result, "Candidate snapshot differs; inspect before updating"
    print(f"Exact symmetric-candidate checks passed: {len(result['rows'])} signed geometries, "
          f"{result['kernel_pair_checks']} kernel pairs, {result['section_value_checks']} section values, "
          f"{result['recursive_steps_checked']} recursive steps.")
