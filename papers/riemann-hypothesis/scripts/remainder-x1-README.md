# Orthogonal Remainder at Support Width One

Companion to `../tex/main-orthogonal-remainder-x1.tex` and
`../pdf/Orthogonal_Remainder_Support_Width_One.pdf`.

This is a computer-assisted certificate for the full arithmetic form on
`C_c^infinity(-1/2, 1/2)`, with the norm-two Gaussian prime-ideal edge.
It is not an RH proof or a compact-kernel transport construction.

## What Is Certified

- All Gamma, endpoint, and prime coefficients are unchanged.
- The first 64 sine coefficients form the low block.
- Every mode above 64 is covered by an analytic coercivity estimate.
- Cross columns through 8192 are computed with outward-rounded intervals.
- All later cross columns are covered by a Hilbert--Schmidt tail bound.
- A finite Schur lower bound of exactly `1/100` is certified by positive
  interval LDL pivots. This is not a floating-point eigenvalue diagnostic.
- Completing a square yields the exact infinite-dimensional map `D` in
  the note and proves `Q[g] >= (1/100) ||g||^2` on the stated test space.

The analytic infinite-mode bounds are proved in the note. The code
certifies their constants and the remaining finite inequality. The output
flag `all_sine_modes_accounted_for` has this precise, support-width-one scope.

## Reproduce

Use Python 3.11+ and install `python-flint==0.8.0` in an isolated environment.
NumPy is needed for the regression tests and exploratory probe, but not
for the certificate itself. From this script directory:

```sh
python3 -B certify_remainder_x1.py --json remainder_x1_certificate.json
python3 -B certify_remainder_x1.py --bits 160 --terms 32 --json remainder_x1_certificate_160.json
python3 -B -m unittest -v test_remainder_x1 test_joint_gram
```

Both recorded certificate runs pass. There are 9 new regression tests
and 12 earlier joint-Gram tests, all passing. Coefficient tests compare
the closed translation formula with independent quadrature and the full
matrix with the preceding implementation. Failure tests reject indefinite
matrices, uncertain pivots, and an insufficient tail bound.

`remainder_probe.py` is exploratory floating-point code for other windows,
restricted to the fixed prime packet in `audit_joint_gram.py`. It is not
part of the certified inequality and does not certify wider windows.

## No Hidden Positivity Input

The certificate imports no arithmetic zero list, zeta evaluation, prime
classifier, or factorization routine. The sole visible edge is the fixed
norm-two ideal. Gamma constants and digamma evaluations use Arb. Every
omitted exponential term is enclosed explicitly. Negative eigenvalues
are not clipped, and the cross block is not rescaled to force positivity.

The square roots defining `D` belong to subblocks proved positive first;
they are not an assumption that `G-M` is positive. Their identification
with specific compact grades remains unproved. The interval radius and
Schur parameter do not modify the arithmetic form.
