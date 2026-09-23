# Graph-Lift Spectral Repair

Companion to `../tex/main-graph-lift-spectral-repair.tex` and
`../pdf/Graph_Lift_Spectral_Transfer_Repair.pdf`.

## Proved Result

A bounded injective dense-range intertwiner between two Hilbert-Schmidt
operators preserves every nonzero generalized eigenspace, its algebraic
multiplicity, and `det_2`. An inverse norm bound is not necessary. The note
proves this using Riesz projections and supplies a sufficient graph-core
Schatten estimate.

The new adjoint-compatible transfer theorem proves more: if the intertwiner
also intertwines the adjoints, its polar decomposition gives unitary
equivalence. Thus exact reducing-graph closure makes graph Schatten control
automatic; there is no separate graph Hilbert-Schmidt estimate to assume.

For the actual arithmetic compressed shift the note retains its original
rank-one boundary term. Conditional on two-sided covariance with an
auxiliary Clark boundary transport, graph Hilbert-Schmidt membership is
equivalent to admission of the explicit vector
`k(lambda) = 1 - conjugate(theta(0))*theta(lambda)` to the kernel-readout
domain. Its compact norm, not just its known source norm, is needed.
Changing the auxiliary resolvent point back to the original normalization
point preserves this conclusion and the original characteristic pencil.

## Compact Norm Calculation

Section 4 now derives the native norm in the fixed tensor-kernel carrier:
for raw monomial coefficients `d[n,alpha]`, it is
`sum alpha!/(3n)! * abs(d[n,alpha])^2`. Under the preceding two-sided
covariance hypothesis, the boundary-vector norm becomes
`sum mu[j] * q[j]`, with explicit source spectral weights `mu[j]` and
compact image norms `q[j] = ||C e[j]||^2`.

The manuscript does not specify those compact images. An exact cross-reading
Gram identity is sufficient instead: individual coefficients are not a
necessary proof input. The actual arithmetic norm is still reported as
uncomputed, not as zero or infinity, because that identity has not been
established for the specified arithmetic readout.
The kernel tower fixes a norm for supplied coefficients; it does not
automatically identify the separate closure-response carrier with that tower.

At omega=1 an independent ball-arithmetic calculation gives source squared
norm approximately 0.54814090363061990919. This is explicitly NOT used as
the compact norm without a source-anchored Gram identity. With that identity,
every normalized source basis image has norm one as a theorem, and the
compact boundary norm equals this source value.

The weighted-shift counterexample disproves the old inference that defining
a pullback graph norm alone preserves the determinant class. It is not a
counterexample to RH, and it is not an alternative DRK model.

The shorter rootwise confinement theorem does not require a graph
determinant. These are alternative routes, not additional closure axioms.

## Cross-Reading Identity

Section 5 now proves that equality of all mixed Gram entries for the same
packets gives a unique unitary cross-reading between their closed spans.
Null relations and all infinite Cauchy limits are preserved. A closed
readout agreeing on this core must be that everywhere-defined isometry.
If the common source form is the original arithmetic Hilbert pairing,
this gives `q_j=1`, the boundary norm, and graph Schatten control at once.
No separate Clark covariance assumption or coefficient calculation is
needed for this norm conclusion.

The existing `main-dual-map-reproduction-preservation.tex` already proves
such a Gram identity for its explicit holomorphic ball-to-compact tensor
map `Pi`. Section 5 repeats the actual moment cancellation and whole-kernel
Gram calculation, not just the determinant identity. The coefficients
come from the fixed source and target kernel moments.

That source is the holomorphic Bergman space `A^2(B)`. The explicitly
isometric arithmetic Casimir embedding instead lands in radial L2 space.
Its source-normalized Gram is already proved by the isometric adjoint;
Section 5 retains that identity with the unitary Cayley coordinate factor.
The existing compact root readout is also not identified with `Pi`.
These domains must not be equated merely because they are on the same
noncompact face. The note states the direct alternative as the exact
arithmetic model-kernel identity for the actual compact images:
`<h_w,h_z> = (1-theta(z)*conjugate(theta(w)))/(1-z*conjugate(w))`.
The right-hand side is already the actual radial packet Gram. Establishing
the equality for the compact mates on this kernel core suffices; defining a different copy
of the source space would not identify the manuscript's existing readout.

## Scope

The global arithmetic expression and its non-recursive continuation are
retained. Existing joint Gram cancellation and conditional global gluing
are retained. The analytic estimate is now proved under exact two-sided
covariance and one-vector admission, or directly from the source-anchored
shared-Gram identity. The latter is verified for the existing ball tensor
map but not identified with the specified arithmetic map. Rootwise
arithmetic/kernel covariance remains distinct from auxiliary boundary
covariance. The concrete application is not complete. The note does not
claim RH or replace the arithmetic operator by a unitary boundary completion.

The historical grassroots and dual-graph manuscripts are unchanged. This
note supplies a corrected replacement statement; applying it unconditionally
to those manuscripts would still require verifying its concrete hypotheses.

## Existing Proof Sources

- `../tex/main-grassroots-drk-spectral-closure.tex`: `eq:commonnorm`,
  `eq:rootcoremap`, `thm:graphlift`, and `thm:rootcovariance`.
- `../tex/main-zeta-gamma-dual-graph-equivariance.tex`:
  `thm:graphliftedcharacteristicpencil`.
- `../tex/main-arithmetic-compact-schur-identification.tex`:
  `prop:cancellation`, `thm:admission`, and `thm:infinite`.
- `../tex/main-width-exhaustion-kernel-transport.tex`: `thm:gluing` and
  `cor:translation`.
- `../tex/main-off-diagonal-closed-response.tex`: `thm:forced` and
  `eq:dynamicclosure`; the admitted range is not automatically the
  arithmetic root graph.
- `../tex/main-zeta-gamma-closed-model-defects.tex`:
  `eq:modeldefectvectors`, `eq:exactclarkperturbation`, and
  `thm:positiveshiftboundarynogo`. The new proof uses the boundary completion
  only as an auxiliary term and retains its exact difference from the
  arithmetic resolvent.
- `../tex/main-infinite-compact-carrier-admission.tex`: `eq:infinitecarrier`
  and `eq:tensorkernel`, fixing the tensor-grade kernel norms.
- `../tex/main-dual-map-reproduction-preservation.tex`: `eq:Pi`,
  `thm:Pi`, and `eq:kernelGram`, the explicit whole-ball tensor isometry.
- `../tex/main-zeta-gamma-explicit-kernel-core-intertwiner.tex`:
  radial Casimir bridge and characteristic-model coisometry. Its target
  is not the holomorphic source of the preceding `Pi`.

These labels identify exactly which earlier conclusions and hypotheses
were retained. Global arithmetic continuation is not an outstanding item.

## Checks

From this scripts directory:

```sh
python3 -m unittest -v test_graph_lift_checks
python3 graph_lift_checks.py
python3 -m unittest -v test_compact_boundary_norm
python3 compact_boundary_norm.py
python3 compact_boundary_norm.py --arithmetic
python3 -m unittest -v test_cross_reading_checks
python3 cross_reading_checks.py
```

The 19 tests use exact rational finite matrices for the shift, nonnormal
Jordan blocks, reducing graphs, and admitted versus unadmitted rank-one
vectors. A two-zero Blaschke model with zeros 3/5 and 5/13 verifies the
defect identities and both real Clark phases. These are operator checks,
not substitutes for the arithmetic or compact-kernel construction.
The report keeps actual kernel covariance and compact boundary-norm
verification explicitly false. Finite computations are diagnostics; the
infinite-dimensional conclusions are proved in the note.

The new norm script adds ten checks, for 29 total when `python-flint` is
available. Eight use exact rational arithmetic; two use Arb to check the
source value at 192/256 bits and the independent identity Xi_K(2)=Catalan/3.
Without `python-flint`, only those two source checks skip; the `--arithmetic`
report requires it. Native-kernel diagnostic images are supplied explicitly
and are never substituted for the actual arithmetic readout.

Nine additional cross-reading tests bring the total to 38. They check exact
kernel moment ratios through degree 30, normalized monomial norms, mixed
polynomial and kernel packet Grams, dependent packet null relations, and
the distinction between the transported tensor response and the unchanged
cubic kernel. Infinite completion is proved in the note, not inferred from
these finite checks. The report does not claim arithmetic identification.
