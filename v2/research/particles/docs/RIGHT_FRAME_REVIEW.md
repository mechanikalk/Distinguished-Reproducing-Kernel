# Full-frame columns and rectangular observable copies

This milestone checks the [pasted technical review](../sources/proposed-phase-review-2026-10-27.txt)
against the actual standalone sources. Its full-frame proposal gives useful
new representation constructions. Its identification of these constructions
with physical fermion generations does not follow. The new modules derive
their actions, dimensions and successor characters from existing modes, with
no additional admitted data, particle table, physical selection premise or
axiom. Frozen upstream sources are unchanged.

The phrase "existing modes" here means the inherited concrete quarter-return
realization. Its admission and orientation choices are already present in the
upstream source. Current upstream exact selection and selected-generator
identification are genuine additional proofs; their specific candidate and
constructor scope is recorded in [the premise inventory](PREMISE_INVENTORY.md).
They are not a classification of every possible kernel or evaluator.
The [provenance audit](OBSTRUCTION_PROVENANCE.md) records this boundary and
traces the older restrictions without treating imported theorems as universal
obstructions. `ModePhaseMatter` imports none of those obstruction modules.

## Carriers and action conventions

Write an actual mode's retained full carrier frame as `H : U(3)` and its
retained tangent frame as `F : U(2)`. The comparison group consists of pairs
`p=(P,B)` with equal determinants. The previously proved transformation laws
are

```
comparison:  (H,F) -> (P H, B F)
successor:   (H,F) -> (H q, F J),  q=diag(J,1), J=[[0,1],[-1,0]].
```

These equations describe actual modes, not independently stipulated matrices.
The existing cover writes `P=z² A, B=z³ V`. The distinction between a vector
observable and its scalar coefficients matters: if `O(p m)=rho(p) O(m)`,
the existing scalar pullback is `p.f(m)=f(p⁻¹ m)`. Thus coefficients
`f_L(m)=L(O(m))` carry `L -> L ∘ rho(p⁻¹)`, the **dual representation**.
The adjoint case obscured this distinction; the fundamental case does not.

## Proved column construction

`FullFrameColumns` reads the existing `H`. Its actual-mode span is all
`M₃(C)`, not a postulated ambient space. Changing its right basis to the
already constructed eigenbasis of `q` gives three columns, each with forward
comparison action `v -> P v`. This gives an exhaustive equivariant
decomposition of this nine-dimensional readout.

Each column's scalar coefficient space is a three-dimensional dual
fundamental representation. The three spaces are mutually equivalent and
their sum is injective as functions on actual modes. Their successor phases
are **`i,-i,1`**. There is no `-1` column. In the review's `UPhase(k)e₂`
ordering the phases are `1,-i,i`; changing the ordering does not remove the
fixed column.

| Object | Comparison representation | Circle weight | Dimension per copy | Copies in this readout |
| --- | --- | --- | --- | --- |
| Forward column `H v` | carrier fundamental, frame trivial | +2 | 3 | 3 |
| Scalar coefficients of a column | dual carrier fundamental, frame trivial | -2 | 3 | 3 |

Theorems include `generated_eq_top`, `decomposition_equivariant`,
`fundamental_irreducible`, `observable_successor`, `dualEquiv`,
`copy_equivariant`, `component_dimension`, `combineComponents_injective`,
and `dual_covering`. This is a representation result for a specified
readout, not a selection of three physical generations.

## Corrected rectangular construction

For a fixed `3×2` seed `Y`, use

```
O_Y(m) = H(m) Y F(m)†.
```

`FullFrameBifundamental` derives its forward action `Y -> P Y B†`,
with circle weight `2-3=-1`. Its scalar coefficients carry the dual
action, with weight `+1`. No spacetime action or chirality is supplied.

The successor acts on seeds by `Y -> q Y J†`. The existing eigenframes
diagonalize this action and give the **complete six-dimensional seed
decomposition**:

| Successor phase | 1 | -1 | i | -i |
| --- | ---: | ---: | ---: | ---: |
| Independent seed directions | 2 | 2 | 1 | 1 |

The coefficients of every nonzero seed detect the entire dual of the
six-dimensional rectangular output. This is proved by evaluating actual
modes, extending by the existing unitary matrix spanning theorems, and
isolating matrix entries. It is not inferred from the dimensions alone.

In the certified eigenframes, select the three matrix units
`E_(0,1), E_(2,1), E_(2,0)`. Their phases are respectively `-1,i,-i`.
`BifundamentalCopies` proves that their coefficient spaces are mutually
equivalent under the same complete comparison group, each has dimension
six, and their sum is injective. Thus **three independent equivalent
six-dimensional observable copies with three nontrivial phases do exist**.
`RectangularCoefficients.combineCoefficients_injective` also proves all six
seed copies are jointly independent. `BifundamentalEnvelope.envelope_eq_span`
and `dimension` identify their sum with the complete **36-dimensional** span
of this rectangular coefficient family. Its actual successor phase dimensions
are `12,12,6,6` at `1,-1,i,-i`, as proved by `phase_dimensions`,
`envelopeReturn_actual` and `decomposition_return`. This exhausts this
specified bilinear coefficient family, not all functions of modes.

The six available copies also show why this is not a theorem that
the construction selects exactly three copies. In particular the `-1` seed
space has a second direction, and the fixed seed space has two.

The existing right carrier action alone is insufficient to move between
both frame eigenlines. `ModeFrameRight` constructs the missing right-frame
map on actual modes:

```
(H,F,c) -> (H,F V,c),  V in SU(2).
```

It adjusts placement and reconstructs the state using the already available
`stateWith`. It preserves the original contents, is invertible, commutes with
comparison, and commutes with right carrier translation. Combining these
maps takes seeds to `U Y V†`. Theorems `rightPair_act`,
`observable_rightPair` and `translate_equivariant` establish this source
bridge. There is no new independent frame variable or admission hypothesis.

## Why the proposed square formula fails

The review instead proposed `H X carrier(F)⁻¹`, a `3×3` output. Its tangent
input columns carry the rectangular representation, but its distinguished
input column carries the triplet representation. These have different frame
actions and weights.

For the exact previously defined seeds `XPhase(k)`, the new Lean certificates
show:

| Original seed | Tangent input columns | Distinguished input column |
| --- | --- | --- |
| `XPhase 0`, phase -1 | nonzero | zero |
| `XPhase 1`, phase i | zero | nonzero |
| `XPhase 2`, phase -i | zero | nonzero |

Consequently these are one bifundamental and two triplet sectors, not three
copies of one bifundamental. Right translation of `H` also sends the square
seed to `U X`, not `U X U†`; the old adjoint conjugation proof cannot simply
be reused. `square_tangent`, `square_distinguished`, and the
`original_seed_*` certificates record this mismatch.

## Claims in the review that remain unsupported

- **Any multiplet gives three independent translates.** Commuting right
  translations give equivalent images of an invariant subspace, but the
  images can coincide. `RightTranslationAudit` proves this on existing
  modes: every function of the retained state is unchanged by carrier-right
  translation. Even the nonzero constant line gives a counterexample to
  independence. New column and rectangular independence proofs are needed.
- **The previous obstruction disappears.** The earlier original-matter and
  constant-quotient obstructions already quantify scalar functions on the
  actual mode orbit and its actual successor. They remain valid. The new
  carrier-nontrivial representations are different from the color-trivial
  section carrier and its nine-dimensional quotient. A source-specific
  obstruction is not contradicted by a different representation.
  Their validity is within the inherited realization and the expressly
  specified section/scalar-readout conditions, not every realization of the
  full theory; see the [source audit](OBSTRUCTION_PROVENANCE.md).
- **Three charts or a Weyl count select three physical states.** The existing
  coordinate normalizations do not prove that chart descriptions are
  independent states or generations. The quoted topology is not bridged
  to a physical representation in Lean. For the actual right action, a
  normalized full mode stays normalized only when the right carrier element
  is the identity; the review's claimed U(2) stabilizer belongs to a
  different, reduced projective-line description.
- **Cubic kernel degree supplies a three-dimensional physical depth law.**
  `GenerationAudit.characteristic_eq_cubic` calculates the explicitly defined
  diagonal matrix `diagonalDepth(a,b,c)`. It does not derive that matrix as
  the mode's physical depth operator. The actual native radial carrier has
  four channels, with calculated Casimirs `0,3,8,15`. Positivity of three
  channels does not identify equivalent matter copies, generations or mass.
- **The quoted adjoint theorem proves general irreducibility.**
  `AdjointCarrier.orbitSpan_unit_eq_traceless` proves that the selected root
  seed has the full traceless orbit span. It is not, by that statement alone,
  a theorem that every nonzero traceless vector has that property.
- **Abstract representation labels identify particles.** The determinant
  quotient and integer central weights are proved, but names such as a
  particular quark species, physical chirality, spacetime spin and mass need
  their own source-derived identifications. None is supplied by these new
  observables. No particle table is assumed here.

The review's file totals describe neither the immediately preceding checked
snapshot nor the present one. Before this milestone the package had 49
particle modules and 32 vendored modules. The current machine-readable
counts, complete declaration axiom audit and source digest are recorded in
`verification/last-run.json`; historical review counts are not verification.

## Consequence for the paper

A defensible mathematical statement is: *the retained full frames construct
equivalent observable representations whose multiplicity spaces carry
calculated four-cycle phases*. The fundamental readout gives three copies
with one fixed phase; the rectangular readout supplies six seed directions,
from which three independent equivalent copies with nontrivial phases can
be exhibited. Calling the latter exactly three physical generations would
still require a proved physical readout and selection that the present
construction has not provided. The paper's open TeX source was not changed
in this Lean-review milestone.
