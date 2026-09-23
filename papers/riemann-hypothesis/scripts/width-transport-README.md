# Width Exhaustion and Compact-Kernel Transport

Research companion to the joint Gram-identity and width-one remainder notes.
This extends the certified support width to X = 2 and states the exact
additional identity needed to identify the remainder D with compact-kernel
transport. It does not prove all-width positivity or RH.

## Results

- At X = 2, the exact arithmetic form satisfies Q[g] >= 10^-6 ||g||^2 for
  tests supported in (-1, 1). The certificate accounts for every mode, not
  just the computed finite matrix.
- The visible Gaussian prime-power norms are 2, 4, and 5. Norm 5 contributes
  both split prime ideals.
- The proof retains logarithmically growing high-mode weights and separates
  the cross-column tail into a rank-two leading term and a bounded remainder.
- If positive exact Gram factorizations exist on an unbounded exhaustion of
  windows, their range spaces glue by canonical isometries. No uniform
  positive margin or additional compatibility assumption is needed.
- The compact branch k = n - 1 fixes the half-density coefficient
  N(p)^(-m/2), conditional on that branch selection. It does not yet determine
  a full compact-kernel Gram factorization.
- The naive orthogonal sum of prime-edge defects diverges. The common
  diagonal anchor must cancel before taking the positive completion.
- The bare periodic, integral-weight Cartan action cannot intertwine the
  global arithmetic translation form. This does not exclude a different,
  nonperiodic response operator on the compact carrier.

The unbounded-width positivity hypothesis and the exact compact-grade Gram
and covariance identities remain unproved. These distinctions are explicit
in the note and in the machine-readable certificate flags.

## Files

- `../tex/main-width-exhaustion-kernel-transport.tex`: derivations and proofs.
- `../pdf/Width_Exhaustion_Compact_Kernel_Transport.pdf`: compiled note.
- `certify_width_transport.py`: outward-rounded Arb certificate.
- `test_width_transport.py`: ten regression and formula checks.
- `width_transport_probe.py`: floating-point exploration, not a certificate.
- `width_two_certificate.json`: 160-bit run, 32 exponential terms.
- `width_two_certificate_192.json`: repeated 192-bit run, 40 terms.

The certificate imports the existing `ldl_positive` helper from
`certify_remainder_x1.py`. The tests and numerical probe also use existing
`audit_joint_gram.py` and `remainder_probe.py`.

## Reproduction

Use Python with python-flint 0.8.0. NumPy is additionally needed for the
tests and exploratory probe. Run from this scripts directory:

```sh
python3 -B certify_width_transport.py --width 2 --low-modes 256 --last-column 32768 --terms 32 --bits 160 --margin 1/1000000 --json /tmp/width-two-160.json
python3 -B certify_width_transport.py --width 2 --low-modes 256 --last-column 32768 --terms 40 --bits 192 --margin 1/1000000 --json /tmp/width-two-192.json
python3 -B -m unittest -q test_width_transport test_remainder_x1 test_joint_gram
```

Both saved certificate runs passed. Their first omitted-mode weight is
approximately 0.75104985, their residual tail bound is below 9.792e-7, and
every interval LDL pivot is positive. The minimum pivot lower bound exceeds
0.01646767. A pivot bound is not an eigenvalue bound; the certified Schur
margin is the separately subtracted rational number 1/1000000.

The 160-bit and 192-bit runs took approximately 42 and 45 seconds on the
development machine. All 31 tests passed, including 21 from the earlier
Gram and remainder scripts. These timings are not portable benchmarks.

The fixed arithmetic packet in the certificate is complete only for
0 < X < log(13). The script deliberately rejects widths outside that range
and interval-ambiguous prime-edge or chain-length boundaries. Rational
width strings are recommended. Extending the packet alone does not prove
positivity at further widths. A failed sufficient bound is not evidence
that Q itself is negative.

For the document, from the paper directory:

```sh
env LC_ALL=C LANG=C latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/tmp/rh-width-note tex/main-width-exhaustion-kernel-transport.tex
```

No arithmetic zeros, external primality oracle, sign clipping, or imposed
positive spectrum enters the certificate. Positivity is established by the
stated analytic inequalities and verified interval pivots.
