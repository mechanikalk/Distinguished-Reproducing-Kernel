# Radial Compact-Dual Gram Preservation Test

Companion to `../tex/main-radial-compact-gram-test.tex` and
`../pdf/Radial_Compact_Dual_Gram_Preservation_Test.pdf`.

## Result and Scope

This note tests the literal continuation of radial Casimir waves while
retaining their original Plancherel coefficients. It does not define a new
DRK norm, replace the closure-response carrier by scalar CP2 L2, or assert
that every possible cross-reading fails.

The calculation gives an exact scalar compact Gram:

```text
A(t) = sinh(pi*t)/(pi*t), A(0) = 1
G(t,s) = 2*A(t)*A(s)*sum(n/((n*n+t*t)*(n*n+s*s)), n=1,...)
```

This is not the identity pairing of noncompact radial spectral coefficients.
Disjoint nonnegative spectral packets, orthogonal in the source, have
strictly positive compact pairing. On bounded spectral intervals the
literal compact synthesis is Hilbert-Schmidt, not isometric.

That full-radial result alone does not exclude an isometry on the proper
arithmetic range. The note separately computes the original arithmetic
boundary vector's spectral coefficient in one Weyl channel. Its ordinary
unchanged-coefficient compact wave sum diverges, and its finite-cutoff
images are not Cauchy in scalar compact L2. This is not a statement about
every possible unbounded analytic continuation or distributional readout:
spectral cutoffs need not converge in such a map's graph norm.

The same compact waves have finite scalar norms but infinite compact
Casimir gradient form. A formal Casimir differential identity therefore
does not give admission to the positive self-adjoint compact operator.

The established source isometry J_omega and its exact arithmetic Gram are
retained, as is the holomorphic ball-to-tensor kernel isometry. The remaining
identity is `J_omega* S* S J_omega = I` as a form on an actual dense
arithmetic core, for the independently specified compact response S.
Neither an imposed normalization nor an unrelated unitary copy establishes
this identification. The note does not claim RH.

## Source Traceability

- `../tex/main-zeta-gamma-kernel-metric-transport.tex`:
  `eq:casimirfamily`, `eq:readouts`, `eq:compactpacketnorm`,
  `eq:rootpacketgram`, and `eq:dualcontinuation`. The distinction between
  the kernel-generated closure-response carrier and scalar compact L2 is
  explicit in this source and retained here.
- `../tex/main-zeta-gamma-explicit-kernel-core-intertwiner.tex`:
  signed Weyl merge, spectral coordinate map, and isometric adjoint.
- `../tex/main-graph-lift-spectral-repair.tex`: Section 5, shared-Gram
  completion, explicit ball tensor map, and radial arithmetic Gram.
- NIST DLMF 15.6.1, 15.8.2, and 15.8.10: hypergeometric integral,
  large-variable connection formula, and zero-balanced boundary expansion.
- Gorbachev, Ivanov, and Tikhonov, arXiv:2112.05802, Section 2:
  Jacobi transform normalization, converted to the displayed weight t dt.

## Checks

From the installed scripts directory:

```sh
python3 -B -m unittest -v test_radial_compact_gram_checks
python3 -B radial_compact_gram_checks.py
```

Five tests use only exact standard-library Fraction arithmetic. Six further
tests require python-flint for Arb/Acb interval arithmetic; they are skipped
if it is absent. The report also imports the adjacent
`compact_boundary_norm.py` to retain the original arithmetic normalization.

The checks cover compact Jacobi norms and mixed moments, threshold-wave
coefficients, a proved series-tail bound, Gamma/Plancherel normalization,
the Euler bound, and the arithmetic tail estimate. The interval tests do
not sample arithmetic root locations. The infinite-dimensional conclusions
are proved in the note, not inferred from finite tests.

At omega=1 the existing source norm squared is approximately
0.54814090363061990919. It is not relabeled as the compact norm. The report
explicitly leaves abstract DRK preservation unproved.
