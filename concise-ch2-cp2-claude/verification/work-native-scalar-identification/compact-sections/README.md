# Native compact generated sections

`NativeCompactSectionIdentification` is the seven-module mathematical entrypoint.
It reconstructs the finite generated section carrier and its positive reproducing
pairing from the exact native compact kernel over the previously constructed
Gaussian-rational field. No section-module, inner-product, dimension, spanning,
point-group, or positivity hypothesis is supplied to this reconstruction.

The actual kernel is expanded in the original ten monomials, in order
`1,x,x²,x³,y,xy,x²y,y²,xy²,y³`, with weights
`1,3,3,1,3,6,3,3,3,1`. The ten original rational interior probes and their explicit
inverse interpolation table recover every coefficient. An explicit ten-row
presentation at those probes realizes every vector.

The carrier is finite native row presentations modulo equality of their kernel
response. Its addition, negation and scalar action descend from the row formulas;
their laws are proved. `coordinates` and `fromCoordinates` are explicit inverses.
The exact original `NativeJointGenericSentence.Generated` predicate is equivalent
to reconstruction of each indexed section from its ten sample values. This is a
characterization requiring equality of functions, not a decision procedure for
membership of an arbitrary function in the generated span.

The pairing is `sum_i star(c_i) * d_i / weight_i`. It reproduces evaluation,
has the actual native compact kernel as its Gram matrix, and is positive definite
by a concrete rational sum of nonnegative norms. Reproduction and left
sesquilinearity uniquely determine a candidate pairing on this constructed
carrier. These candidate conditions are used for uniqueness only.

The source chain is:

1. `NativeCompactSectionCore`: exact kernel and row expansions.
2. `NativeCompactSectionPairing`: derived inverse-weight pairing and reproduction.
3. `NativeCompactSectionPositive`: rational energy and positive definiteness.
4. `NativeCompactInterpolation`: original probes, inverse table, coefficient recovery.
5. `NativeCompactKernelSpan`: explicit ten interior rows for every coefficient vector.
6. `NativeCompactGeneratedSections`: actual row quotient, group/scaling laws, pairing uniqueness.
7. `NativeCompactSectionIdentification`: both coordinate inverses and exact `Generated` characterization.

This proves the compact algebraic section reconstruction over Gaussian rationals.
It does not select the full original complex scalar carrier, prove analytic
completion of the noncompact section space, reconstruct global projective
geometry, or prove uniqueness of the primitive whole datum. The constructed
Gaussian field and Lean's foundational dependencies remain in the import/proof
closure. No Mathlib, Drk, or ComplexInterpretation is imported here.

`owned-axioms.json` inventories every declaration owned by these seven modules
using Lean's built-in `collectAxioms`. `summary.json` binds the selected strict
builds, exact source/snapshot/artifact/compiler/direct-import hashes, inventory,
and interpolation handoff. This bounded check does not claim a fresh full
transitive dependency-graph or external artifact-forest audit. Failed build
attempts remain preserved under `builds`.
