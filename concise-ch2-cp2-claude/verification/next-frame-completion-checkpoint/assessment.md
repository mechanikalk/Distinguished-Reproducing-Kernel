# A bounded next scalar-derivation step

The checked private result removes dependence on an auxiliary transverse frame
completion, conditional on a supplied complex-linear equivalence fixing the
number-line vector subspace pointwise. It does not derive a field from the
admitted datum. The complete main checkpoint is unchanged.

## What the current development actually constructs

`ProjectiveConstruction` defines typed point/line trees. Joins and meets are
evaluated with the existing complex cross product. The add, negation,
subtraction and multiplication data are literal trees, not definitions using
their expected scalar answers. `ProjectiveArithmetic` compares their outputs
to complex arithmetic using the finite coefficient-certificate semantics.
Its representative laws, and the quotient laws in `ProjectiveInterpretation`,
then use the injective complex readout and existing field laws.

`CarriedArithmetic.stateFrame` uses the actual admitted state's three carried
vectors. Its fourth calibration point is their module sum. Thus there is no
extra free frame parameter in that definition, but the sum still presupposes
the complex module. The actual carried frame equivalence uses unit phase and
unit direction from `GluedAdmitted`; its inverse uses proved frame unitarity.
It does not create an admitted state or recover a fourth projective point
from three uncalibrated rays.

`PowerCertificateSemantics.powerConstruction` is the actual finite incidence
tree starting at constructed `I` and repeatedly composing `mulRecipe`. Its
index and recursion are the existing `Nat`; the finite-plan certificate does
not constitute an internally encoded universal induction theorem.

The Init-only `PolynomialSemanticsCore.Interpretation` separately proves
polynomial consequences of supplied algebraic operations and law fields.
Its empty axiom audit does not by itself construct those operations from
projective geometry. This distinction is retained throughout this proposal.

## The new checked lemma

`Concise.FrameCompletionDraft.completion_independent` uses:

- `E : H ≃ₗ[ℂ] H`, with `H = Fin 3 → ℂ`;
- exact vector equality `E v = v` for every vector incident with the existing
  line `O X` (stronger than fixing only its projective points);
- the same actual input vectors `p,q` incident with that line;
- recursive `Construction.Valid` for every original node;
- incidence of the output with that line.

The destination atom assignment applies `E` to the four frame points and
retains the same actual input vectors. The theorem proves all destination
nodes valid and the two outputs equal up to nonzero projective rescaling.
It calls `CarriedArithmetic.construction_transport`, whose point/line variance
uses actual join/meet uniqueness. No arithmetic answer defines the new output.

For `addConstruction`, `negConstruction`, `subConstruction`, `mulConstruction`
and every existing `powerConstruction n`, output incidence is proved solely
from the last meet with `xAxis`. The five concrete corollaries therefore do
not require a supplied arithmetic correctness or output-incidence premise.
They retain the original recursive validity premise. The power proof covers
every external natural index including zero.

The dependency audit requires `construction_transport`, both join/meet
transport lemmas, both uniqueness lemmas, and pairing transport. It excludes
the old arithmetic coordinate/readout/finite-output comparisons, carried
model comparisons, polynomial coefficient semantics and quotient algebra
interpretations. These exclusions apply to full type-and-proof closures of
all five operation endpoints, not just textual direct calls.

## What this advances, and what it leaves

Once a calibrated number line and a valid incidence recipe are fixed, a
supplied fixed-line change of auxiliary completion cannot change its value.
The special transverse completion is therefore not part of that operation's
projective output under this precise class of frame changes. The existing
rescaling and general transport lemmas did not previously package this
same-input, same-output conclusion with the syntactic final-meet argument.

This does not prove that every pair of legal completions is related by such
an equivalence. It does not derive the calibration or the linear equivalence
from incidence alone, discharge all recipe-validity premises, or provide a
coordinate-free proof of the field laws. A later step could prove an extension
theorem for two calibrated completions; that theorem must itself be derived,
not silently supplied as an incidence axiom. Changing only the three initial
rays does not determine the fourth calibration point.

The residual substrate is explicit: the existing complex field and module,
linear equivalences and duality, bilinear incidence/cross product, nonzero
projective scaling, and Lean's logic. The new module has measured nonempty
axiom closures. No field-elimination or new empty-axiom-core claim is made.
These are statements in the full projective extension; the transformations
need not preserve the Hermitian form or the CH² ball. The existing compact
dual/noncompact signed interpretation and actual-state admission remain
separate consumers.

## Checkpoint boundary

The draft, compiler output, exhaustive owned audit and five proof-route checks
are private. No canonical source, Lake artifact, source ledger or whole-source
coverage status is changed. `inputs.json` pins the inspected source and direct
import artifacts. A first failed compile only exposed Lean's namespace search
path requirement; its log is preserved, and the successful retry used the
same source bytes with private read-only links to coherent main artifacts.
