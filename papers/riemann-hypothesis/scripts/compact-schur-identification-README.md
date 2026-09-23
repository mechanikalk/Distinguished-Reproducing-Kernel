# Arithmetic Compact-Kernel Schur Identification

This applies the algebraic invariants paper's Schur extension to the full
joint matrix `[G M; M M]`, in the order F1,E1,F2,E2,... . It constructs
actual coefficients in the compact section grades O(3r), using the unit
pure monomial Z0^(3r) in grade r. It verifies F*F=G, E*E=M, F*E=M,
E*(F-E)=0, and (F-E)*(F-E)=Q, including mixed arithmetic entries.

The scalar Schur pivots are verified with Arb before their square roots
are taken. There is no spectral square root of Q, zero list, clipping,
or change to the arithmetic form. This is an arithmetic-loaded compact
Gram realization, not a proof that bare geometry determines its arithmetic
coefficients or that its transport is the geometric Casimir.

## Scope

- The existing full width-two coercivity certificate makes the analytic
  recursion valid for all sine modes and all smooth tests at widths <=2.
- New finite certificates: 48 sine modes, 96 joint columns, widths 1,2,4,6,8.
- The Gamma exponential tail is enclosed, and every visible prime-ideal
  power is retained. Gaussian split multiplicities are preserved.
- All modes at widths >2 and unbounded widths are NOT proved.
- A pivot interval containing zero is inconclusive, not a negative result.
  The strict-positive implementation also stops on an exact zero pivot;
  dependent-vector admission would need the appropriate compatibility branch.

## Reproduce

Requires NumPy and python-flint (the existing Arb environment works).
Run from this scripts directory with its sibling modules available:

```sh
python3 -B -m unittest -v test_compact_schur_identification
python3 -B compact_schur_identification.py --widths 1 2 4 6 8 \
  --dimension 48 --terms 256 --bits 2048 \
  --json finite_compact_identification_48.json
python3 -B compact_schur_identification.py --widths 2 --dimension 3 \
  --coefficients --json compact_identification_example.json
```

The wide-window adapter reuses the exact sine Gamma coefficients from
`certify_width_transport.py`, with a complete arithmetic event list from
`faithful_packet_cancellation.py`. It does not use the former's restricted
fixed-prime packet or claim its high-mode tail estimate at new widths.
That distinction is covered by tests against the independent floating-point
Gamma/translation assembly, exact parity checks, and a negative joint-packet
control whose two diagonal blocks are positive.

`finite_compact_identification_48.json` records the pivot enclosures and
all five pairing checks. The optional coefficient export records enclosing
balls for every compact-grade coefficient. Numerical residual intervals
containing zero are consistency checks; exact identities follow from the
LDL recursion. Strict positive pivot enclosures certify the finite joint
matrix, with roundoff and the infinite Gamma remainder included.

Manuscript: `../tex/main-arithmetic-compact-schur-identification.tex`.
PDF: `../pdf/Arithmetic_Compact_Kernel_Schur_Identification.pdf`.
