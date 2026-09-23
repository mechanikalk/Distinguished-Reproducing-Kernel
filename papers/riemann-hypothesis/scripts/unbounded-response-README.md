# Unbounded arithmetic response and exhaustion

Companion source: `../tex/main-unbounded-response-exhaustion.tex`.
PDF: `../pdf/Unbounded_Arithmetic_Response_Exhaustion.pdf`.

## What is established

On a support interval where the exact arithmetic form Q_X is strictly
positive, its minimal derivative response is S_X g = -i g'. The full
L2 form operator is q_X, including Gamma, endpoint and prime translations.
The two exact deficiency vectors are

    f_+ = q_X^(-1) exp(-t)
    f_- = q_X^(-1) exp(t).

Their deficiency indices are (1,1). After normalizing them in Q_X,
every self-adjoint extension adjoins the line eta_+ + exp(i theta) eta_-.
This cancels the entire sesquilinear boundary form. No phase is selected
as an arithmetic answer. This boundary condition is not a substitute for
the compact-kernel mixed-Gram condition E*(F-E)=0.

If Q is nonnegative on all compactly supported tests on R, the full-line
minimal response is essentially self-adjoint. If strictly positive
windows exhaust R, their self-adjoint extensions, embedded in the common
completion and extended by zero on the orthogonal complements, converge
in the strong-resolvent sense to that unique global response, for any
choice of window phases. No uniform coercivity constant is needed.

## What is not established

- Positivity on unbounded support widths remains unproved.
- Compact-kernel synthesis and arithmetic root admission remain unproved.
- Strong-resolvent convergence does not establish determinant convergence.
- An arbitrary local unitary covariance is not the global arithmetic
  covariance; their agreement must be proved beyond the local window.

The note derives an exact separated-packet covariance formula. It isolates
the exponentially growing endpoint term, the complete nearby prime-ideal
power packet and the specified Gamma tail. Their uniformly bounded
residual is a necessary consequence of global positivity, not an assumed
or verified estimate here. No off-diagonal arithmetic entries are dropped.

## Certified computation

`certify_response_deficiency.py` computes an approximation to f_+ at X=1.
It uses `Window` from `certify_width_transport.py` and the previously
certified split-64 inverse bound from `certify_remainder_x1.py`:
tail floor 5/3, Schur margin 1/100. These are proof bounds, not changes
to the arithmetic coefficients. `Window` retains its explicit
X < log(13) guard; this script does not attempt all-width arithmetic.

The finite Galerkin coefficients are exact dyadic midpoints. Every
residual mode through K is evaluated with outward-rounded Arb arithmetic;
the entire omitted tail and its contribution to B r_1 have analytic
bounds. The full Schur inverse estimate retains the cross term.
The lower bound on the exact norm is variational, not obtained by
clipping a negative norm-minus-error estimate.

Saved runs, N=128, 40 Gamma terms, 160-bit precision:

| Last residual mode K | Q-error upper bound | Exact Q-norm enclosure |
| ---: | ---: | ---: |
| 8192 | 4.055518 | [2.577931, 6.633449] |
| 65536 | 3.990116 | [2.577931, 6.568047] |

These are conservative absolute bounds, not high relative accuracy.
Increasing K bounds the same finite approximation more tightly; it does
not increase support width or prove global positivity. Reflection gives
the other deficiency vector with the same bounds.

## Reproduce

Use Python with NumPy and python-flint (tested with python-flint 0.8.0).
From this scripts directory:

```sh
python3 -B certify_response_deficiency.py --json response_deficiency_certificate.json
python3 -B certify_response_deficiency.py --last-mode 65536 --json response_deficiency_certificate_refined.json
python3 -B -m unittest -q test_response_deficiency test_closed_response_operator test_width_transport test_remainder_x1 test_joint_gram
```

The new tests check source coefficients, reflection, the weak adjoint
identity, full boundary cancellation, mismatched phases, the inverse
bound, dyadic serialization and a small all-mode certificate. The
separated-packet identity is independently checked against Fourier
quadrature of the arithmetic form. Floating-point quadrature tests are
regressions, not interval certificates or proofs at unbounded widths.

Verification on September 7, 2026: all 52 tests in the five listed
modules passed. The six-page PDF compiled without LaTeX warnings and
was visually inspected.
