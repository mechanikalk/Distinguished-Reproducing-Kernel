# Incidence recipes in constructed operator scalars

`NativeJointOperatorIncidence.lean` interprets the existing
`IncidenceCertificateCore.Construction` trees in the operator quotient ring.
Its addition, multiplication, negation and subtraction coordinate theorems use
the existing checked coefficient certificates. They compute `(1,x+y,0)`,
`(1,x*y,0)`, `(1,-x,0)` and `(1,x-y,0)` respectively. These operations are the
already constructed point-action operations; no independent ring-law structure
or complex interpretation is supplied.

The module also proves the bilinear dot/cross incidence equations. With an
explicit original point different from zero, every leaf and intermediate node
of each of the four recipes is nonzero. That conclusion uses zero absorption
of the cross product and the final first coordinate one, not field division or
cancellation of arbitrary nonzero scalars.

The remaining inputs are `PointGroup` and its additive `QuarterTurn`. The
coordinate carrier is a new triple of generated operator scalars. It is not
identified here with the original datum's homogeneous carrier. General unique
projective joins/meets, division, anisotropy, positivity and a complete scalar
field are not proved. A nonzero vector over a ring need not be a projective
point in the field sense. The precise validity predicate here asserts only
nonzero vectors at all construction nodes.

Strict proof build: `builds/NativeJointOperatorIncidence/0006/result.json`.
Compiled ownership/axiom inventory:
`builds/OperatorIncidenceAxioms/0002/result.json` and `owned-axioms.json`.
All 107 declarations owned by the theorem module are inventoried, including
86 theorems and generated theorem declarations. Their axiom sets are:
46 empty, 45 `Quot.sound`, 15 `propext` plus `Quot.sound`, and one `propext`.
The collector's 2,058 actual imports contain no Mathlib or Drk module.
Lean's type theory, Nat/list recursion and the measured quotient/extensionality
principles remain. This is not an axiomatic-free-mathematics claim.

All failed local build attempts remain recorded. Existing/frozen Lean sources
and artifacts were not modified.
