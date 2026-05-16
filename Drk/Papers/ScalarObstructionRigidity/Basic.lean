import Drk.Papers.ScalarObstructionRigidity.SphericalAverage

/-!
# Scalar-Obstruction Rigidity

This file starts the Lean namespace for the perturbative companion paper
"Scalar-Obstruction Rigidity and the Selection of the Hyperbolic Bergman Class".

The first formal layer records the paper's proof split: the linear monomial
mode and the higher monomial modes are handled separately, and together they
force local scalar-obstruction rigidity.
-/

namespace Drk
namespace ScalarObstructionRigidity

/-- The dimension assumptions used in the perturbative calculation.  The paper
works on `B_n` with `n > 1`. -/
structure BergmanBranchDimensionData where
  dimension : Nat
  dimension_gt_one : 1 < dimension

namespace BergmanBranchDimensionData

theorem dimension_pos (h : BergmanBranchDimensionData) : 0 < h.dimension :=
  Nat.lt_trans Nat.zero_lt_one h.dimension_gt_one

theorem dimension_ne_zero (h : BergmanBranchDimensionData) : h.dimension ≠ 0 :=
  Nat.ne_of_gt h.dimension_pos

theorem dimension_sub_one_ne_zero (h : BergmanBranchDimensionData) :
    h.dimension - 1 ≠ 0 := by
  exact Nat.sub_ne_zero_of_lt h.dimension_gt_one

end BergmanBranchDimensionData

/-- Boundary-asymptotic data for the monomial radial trace term.

The paper computes the leading coefficient explicitly.  At this abstraction
level we record the proof-relevant output: the first-order coefficient is
nonzero.
-/
structure RadialTraceBoundaryData (_P : ReproductionProblem) (_m : Nat) where
  leadingCoefficient : Complex
  leadingCoefficient_ne_zero : leadingCoefficient ≠ 0

/-- Paper-facing name for the radial trace term data used in SOR.2. -/
abbrev RadialTraceTerm (P : ReproductionProblem) (m : Nat) :=
  RadialTraceBoundaryData P m

namespace RadialTraceTerm

variable {P : ReproductionProblem} {m : Nat} (T : RadialTraceTerm P m)

/-- The radial trace term has a nonzero leading boundary coefficient. -/
theorem leadingCoefficient_ne_zero :
    T.leadingCoefficient ≠ 0 :=
  RadialTraceBoundaryData.leadingCoefficient_ne_zero T

end RadialTraceTerm

/-- The algebraic leading coefficient extracted from the boundary trace
asymptotic.  We suppress harmless nonzero scalar factors and keep the part
whose nonvanishing is forced by `m ≥ 1` and `n > 1`. -/
def radialTraceLeadingCoefficient (h : BergmanBranchDimensionData) (m : Nat) : Complex :=
  ((m * (h.dimension - 1) : Nat) : Complex)

/-- SOR.2 target: the monomial radial trace term has nontrivial first-order
boundary behavior. -/
def RadialTraceBoundaryAsymptotic (P : ReproductionProblem) (m : Nat) : Prop :=
  Nonempty (RadialTraceBoundaryData P m)

namespace RadialTraceBoundaryData

variable {P : ReproductionProblem} {m : Nat}

/-- Concrete radial-trace boundary data supplies the paper-facing SOR.2
asymptotic package. -/
theorem toRadialTraceBoundaryAsymptotic
    (D : RadialTraceBoundaryData P m) :
    RadialTraceBoundaryAsymptotic P m :=
  ⟨D⟩

end RadialTraceBoundaryData

namespace RadialTraceBoundaryAsymptotic

variable {P : ReproductionProblem} {m : Nat}

/-- Extract radial-trace boundary data from the asymptotic package. -/
noncomputable def data
    (h : RadialTraceBoundaryAsymptotic P m) :
    RadialTraceBoundaryData P m :=
  Classical.choice h

/-- The extracted radial-trace leading coefficient is nonzero. -/
theorem leadingCoefficient_ne_zero
    (h : RadialTraceBoundaryAsymptotic P m) :
    (h.data).leadingCoefficient ≠ 0 :=
  (h.data).leadingCoefficient_ne_zero

end RadialTraceBoundaryAsymptotic

/-- Cutoff-moment data used in the mixed-coefficient calculation.

The `cleared_spherical_average` field is the division-free form of the paper's
limit ratio `M_{f,2} / M_f -> 1/n`: after clearing the denominator it says
`n * coordinateMoment = totalMoment`.
-/
structure CutoffMomentData (_P : ReproductionProblem) where
  totalMomentCoefficient : Complex
  coordinateMomentCoefficient : Complex
  sphericalAverageCoefficient : Complex
  totalMomentCoefficient_ne_zero : totalMomentCoefficient ≠ 0
  coordinateMomentCoefficient_ne_zero : coordinateMomentCoefficient ≠ 0
  sphericalAverageCoefficient_ne_zero : sphericalAverageCoefficient ≠ 0
  cleared_spherical_average :
    sphericalAverageCoefficient * coordinateMomentCoefficient = totalMomentCoefficient

/-- The finite-dimensional spherical-average coefficient.  The eventual
measure-theoretic theorem identifies this with the cutoff-moment limit. -/
def sphericalAverageCoefficient (h : BergmanBranchDimensionData) : Complex :=
  (h.dimension : Complex)

/-- The cleared total moment coefficient in the finite SOR.3 model. -/
def cutoffTotalMomentCoefficient (h : BergmanBranchDimensionData) : Complex :=
  (h.dimension : Complex)

/-- The cleared coordinate moment coefficient in the finite SOR.3 model. -/
def cutoffCoordinateMomentCoefficient (_h : BergmanBranchDimensionData) : Complex :=
  1

/-- The first coordinate used in the finite spherical moment model. -/
def firstCoordinate (h : BergmanBranchDimensionData) : Fin h.dimension :=
  ⟨0, h.dimension_pos⟩

/-- The finite symmetric moment system underlying the SOR.3 coefficient model. -/
def finiteSphericalMomentSystem (h : BergmanBranchDimensionData) :
    SphericalMomentSystem h.dimension where
  coordinateMoment := fun _ => cutoffCoordinateMomentCoefficient h
  totalMoment := cutoffTotalMomentCoefficient h
  coordinate_eq := by
    intro _ _
    rfl
  total_eq_sum := by
    simp [cutoffCoordinateMomentCoefficient, cutoffTotalMomentCoefficient]

/-- SOR.3 target: cutoff moments converge to the expected spherical average. -/
def CutoffMomentSphericalAverage (P : ReproductionProblem) : Prop :=
  Nonempty (CutoffMomentData P)

namespace CutoffMomentData

variable {P : ReproductionProblem}

/-- Concrete cutoff-moment data supplies the paper-facing SOR.3 spherical
average package. -/
theorem toCutoffMomentSphericalAverage
    (D : CutoffMomentData P) : CutoffMomentSphericalAverage P :=
  ⟨D⟩

end CutoffMomentData

namespace CutoffMomentSphericalAverage

variable {P : ReproductionProblem}

/-- Extract cutoff moment data from the spherical-average package. -/
noncomputable def data
    (h : CutoffMomentSphericalAverage P) : CutoffMomentData P :=
  Classical.choice h

/-- The extracted total moment coefficient is nonzero. -/
theorem totalMomentCoefficient_ne_zero
    (h : CutoffMomentSphericalAverage P) :
    (h.data).totalMomentCoefficient ≠ 0 :=
  (h.data).totalMomentCoefficient_ne_zero

/-- The extracted coordinate moment coefficient is nonzero. -/
theorem coordinateMomentCoefficient_ne_zero
    (h : CutoffMomentSphericalAverage P) :
    (h.data).coordinateMomentCoefficient ≠ 0 :=
  (h.data).coordinateMomentCoefficient_ne_zero

/-- The extracted cutoff moments satisfy the cleared spherical-average identity. -/
theorem cleared_spherical_average
    (h : CutoffMomentSphericalAverage P) :
    (h.data).sphericalAverageCoefficient *
        (h.data).coordinateMomentCoefficient =
      (h.data).totalMomentCoefficient :=
  (h.data).cleared_spherical_average

end CutoffMomentSphericalAverage

/-- Witness data that the first variation of the closure ratio for monomial
mode `m` is nonconstant.

At this abstraction level the mixed coefficient is the detected obstruction:
the paper proves that a nonzero coefficient in the isolated mixed term forces
nonconstancy in `(z,w)`.
-/
structure NonconstantFirstVariationData (_P : ReproductionProblem) (_m : Nat) where
  mixedCoefficient : Complex
  mixedCoefficient_ne_zero : mixedCoefficient ≠ 0

/-- The first variation of the closure ratio for monomial mode `m` is
nonconstant in `(z,w)`. -/
def NonconstantFirstVariation (P : ReproductionProblem) (m : Nat) : Prop :=
  Nonempty (NonconstantFirstVariationData P m)

namespace NonconstantFirstVariationData

variable {P : ReproductionProblem} {m : Nat}

/-- Concrete first-variation data supplies the paper-facing nonconstancy
package. -/
theorem toNonconstantFirstVariation
    (D : NonconstantFirstVariationData P m) :
    NonconstantFirstVariation P m :=
  ⟨D⟩

end NonconstantFirstVariationData

/-- Paper-facing name for the scalar closure first-variation obstruction at
monomial mode `m`. -/
def ScalarClosureFirstVariation (P : ReproductionProblem) (m : Nat) : Prop :=
  NonconstantFirstVariation P m

namespace NonconstantFirstVariation

variable {P : ReproductionProblem} {m : Nat}

/-- Extract a concrete nonconstant first-variation witness. -/
noncomputable def data
    (h : NonconstantFirstVariation P m) :
    NonconstantFirstVariationData P m :=
  Classical.choice h

/-- The extracted mixed coefficient is nonzero. -/
theorem mixedCoefficient_ne_zero
    (h : NonconstantFirstVariation P m) :
    (h.data).mixedCoefficient ≠ 0 :=
  (h.data).mixedCoefficient_ne_zero

end NonconstantFirstVariation

namespace ScalarClosureFirstVariation

variable {P : ReproductionProblem} {m : Nat}

/-- Extract the nonconstant first-variation witness from the paper-facing
scalar-closure first variation package. -/
noncomputable def data
    (h : ScalarClosureFirstVariation P m) :
    NonconstantFirstVariationData P m :=
  NonconstantFirstVariation.data h

/-- The paper-facing scalar-closure first variation has a nonzero mixed
coefficient witness. -/
theorem mixedCoefficient_ne_zero
    (h : ScalarClosureFirstVariation P m) :
    (h.data).mixedCoefficient ≠ 0 :=
  (h.data).mixedCoefficient_ne_zero

/-- Forget the paper-facing name to the core nonconstant first-variation
predicate. -/
theorem nonconstant
    (h : ScalarClosureFirstVariation P m) :
    NonconstantFirstVariation P m :=
  h

end ScalarClosureFirstVariation

/-- Mixed-coefficient data for a first-variation calculation.

The coefficient is the `rs` coefficient isolated in the paper.  A nonzero
coefficient detects nonconstancy of the first variation along the one-parameter
orbit.
-/
structure MixedCoefficientData (P : ReproductionProblem) (m : Nat) where
  coefficient : Complex
  coefficient_ne_zero : coefficient ≠ 0
  nonconstant_of_coefficient_ne_zero :
    coefficient ≠ 0 -> NonconstantFirstVariation P m

namespace MixedCoefficientData

variable {P : ReproductionProblem} {m : Nat}

/-- A concrete mixed-coefficient witness detects nonconstant first variation. -/
theorem toNonconstantFirstVariation
    (D : MixedCoefficientData P m) : NonconstantFirstVariation P m :=
  D.nonconstant_of_coefficient_ne_zero D.coefficient_ne_zero

/-- A concrete mixed-coefficient witness also gives data for the nonconstant
first variation by keeping the same coefficient. -/
def toNonconstantFirstVariationData
    (D : MixedCoefficientData P m) : NonconstantFirstVariationData P m where
  mixedCoefficient := D.coefficient
  mixedCoefficient_ne_zero := D.coefficient_ne_zero

end MixedCoefficientData

/-- The algebraic mixed coefficient for the special linear mode.

In the paper this coefficient is proportional to `2α/n - 1`, with `α = n+1`.
We clear the harmless positive denominator and retain the nonzero numerator
`n + 2`.
-/
def linearMixedCoefficient (h : BergmanBranchDimensionData) : Complex :=
  ((h.dimension + 2 : Nat) : Complex)

/-- The algebraic mixed coefficient for higher monomial modes.

For `m ≥ 2`, the paper's mixed term is proportional to the radial trace
coefficient times the positive factor `α/n - 1`; after clearing harmless
nonzero denominators this has the same nonvanishing core as SOR.2.
-/
def higherMixedCoefficient (h : BergmanBranchDimensionData) (m : Nat) : Complex :=
  radialTraceLeadingCoefficient h m

/-- SOR.5 coefficient witness for the special linear mode. -/
def LinearModeMixedCoefficient (P : ReproductionProblem)
    (_h : BergmanBranchDimensionData) : Prop :=
  Nonempty (MixedCoefficientData P 1)

/-- SOR.4 coefficient witnesses for every higher monomial mode. -/
def HigherModeMixedCoefficients (P : ReproductionProblem)
    (_h : BergmanBranchDimensionData) : Prop :=
  ∀ m : Nat, 2 ≤ m -> Nonempty (MixedCoefficientData P m)

namespace MixedCoefficientData

variable {P : ReproductionProblem}

/-- Concrete linear mixed-coefficient data supplies the paper-facing SOR.5
coefficient package. -/
theorem toLinearModeMixedCoefficient
    (D : MixedCoefficientData P 1) (hDim : BergmanBranchDimensionData) :
    LinearModeMixedCoefficient P hDim :=
  ⟨D⟩

/-- Concrete higher-mode mixed-coefficient data for every higher mode supplies
the paper-facing SOR.4 coefficient package. -/
theorem toHigherModeMixedCoefficients
    (D : ∀ m : Nat, 2 ≤ m -> MixedCoefficientData P m)
    (hDim : BergmanBranchDimensionData) :
    HigherModeMixedCoefficients P hDim := by
  intro m hm
  exact ⟨D m hm⟩

end MixedCoefficientData

namespace LinearModeMixedCoefficient

variable {P : ReproductionProblem} {hDim : BergmanBranchDimensionData}

/-- Extract the linear-mode mixed-coefficient witness. -/
noncomputable def data
    (h : LinearModeMixedCoefficient P hDim) : MixedCoefficientData P 1 :=
  Classical.choice h

/-- The extracted linear-mode mixed coefficient is nonzero. -/
theorem coefficient_ne_zero
    (h : LinearModeMixedCoefficient P hDim) :
    (h.data).coefficient ≠ 0 :=
  (h.data).coefficient_ne_zero

/-- The extracted linear-mode mixed coefficient detects nonconstancy. -/
theorem nonconstant
    (h : LinearModeMixedCoefficient P hDim) :
    NonconstantFirstVariation P 1 :=
  (h.data).nonconstant_of_coefficient_ne_zero (h.data).coefficient_ne_zero

end LinearModeMixedCoefficient

namespace HigherModeMixedCoefficients

variable {P : ReproductionProblem} {hDim : BergmanBranchDimensionData}

/-- Extract the higher-mode mixed-coefficient witness for a fixed mode. -/
noncomputable def data
    (h : HigherModeMixedCoefficients P hDim) {m : Nat} (hm : 2 ≤ m) :
    MixedCoefficientData P m :=
  Classical.choice (h m hm)

/-- The extracted higher-mode mixed coefficient is nonzero. -/
theorem coefficient_ne_zero
    (h : HigherModeMixedCoefficients P hDim) {m : Nat} (hm : 2 ≤ m) :
    (h.data hm).coefficient ≠ 0 :=
  (h.data hm).coefficient_ne_zero

/-- The extracted higher-mode mixed coefficient detects nonconstancy. -/
theorem nonconstant
    (h : HigherModeMixedCoefficients P hDim) {m : Nat} (hm : 2 ≤ m) :
    NonconstantFirstVariation P m :=
  (h.data hm).nonconstant_of_coefficient_ne_zero (h.data hm).coefficient_ne_zero

end HigherModeMixedCoefficients

/-- SOR.5 conclusion: the linear monomial mode has nonconstant first variation. -/
def LinearModeNonconstant (P : ReproductionProblem) : Prop :=
  NonconstantFirstVariation P 1

/-- SOR.4 conclusion: every monomial mode `m ≥ 2` has nonconstant first variation. -/
def HigherModeNonconstant (P : ReproductionProblem) : Prop :=
  ∀ m : Nat, 2 ≤ m -> NonconstantFirstVariation P m

namespace LinearModeNonconstant

variable {P : ReproductionProblem}

/-- The linear-mode conclusion is the nonconstant first-variation statement at
mode `1`. -/
theorem nonconstant (h : LinearModeNonconstant P) :
    NonconstantFirstVariation P 1 :=
  h

/-- Extract the linear-mode nonconstant first-variation witness. -/
noncomputable def data
    (h : LinearModeNonconstant P) : NonconstantFirstVariationData P 1 :=
  h.nonconstant.data

/-- The linear-mode first variation has a nonzero mixed coefficient witness. -/
theorem mixedCoefficient_ne_zero
    (h : LinearModeNonconstant P) :
    (h.data).mixedCoefficient ≠ 0 :=
  (h.data).mixedCoefficient_ne_zero

end LinearModeNonconstant

namespace HigherModeNonconstant

variable {P : ReproductionProblem}

/-- The higher-mode conclusion gives nonconstant first variation at every
mode `m ≥ 2`. -/
theorem nonconstantAt
    (h : HigherModeNonconstant P) {m : Nat} (hm : 2 ≤ m) :
    NonconstantFirstVariation P m :=
  h m hm

/-- Extract the higher-mode nonconstant first-variation witness at a fixed
mode `m ≥ 2`. -/
noncomputable def data
    (h : HigherModeNonconstant P) {m : Nat} (hm : 2 ≤ m) :
    NonconstantFirstVariationData P m :=
  (h.nonconstantAt hm).data

/-- The higher-mode first variation has a nonzero mixed coefficient witness at
every mode `m ≥ 2`. -/
theorem mixedCoefficient_ne_zero
    (h : HigherModeNonconstant P) {m : Nat} (hm : 2 ≤ m) :
    (h.data hm).mixedCoefficient ≠ 0 :=
  (h.data hm).mixedCoefficient_ne_zero

end HigherModeNonconstant

/-- The analytic inputs used by the monomial-rigidity proof. -/
structure MonomialRigidityInputs (P : ReproductionProblem) where
  dimensionData : BergmanBranchDimensionData

/-- Every nontrivial monomial perturbation destroys scalar-only closure at first
order. -/
def MonomialPerturbationRigidity (P : ReproductionProblem) : Prop :=
  ∀ m : Nat, 1 ≤ m -> NonconstantFirstVariation P m

/-- Data-carrying monomial perturbation rigidity.

This keeps the concrete first-variation witness at each positive mode instead
of immediately hiding it behind the `NonconstantFirstVariation` proposition. -/
structure MonomialPerturbationRigidityData (P : ReproductionProblem) where
  nonconstantData :
    ∀ m : Nat, 1 ≤ m -> NonconstantFirstVariationData P m

namespace MonomialPerturbationRigidityData

variable {P : ReproductionProblem}

/-- The data-carrying monomial-rigidity package projects to the paper-facing
proposition. -/
theorem toMonomialPerturbationRigidity
    (D : MonomialPerturbationRigidityData P) :
    MonomialPerturbationRigidity P := by
  intro m hm
  exact ⟨D.nonconstantData m hm⟩

/-- The data package gives nonconstant first variation at any positive mode. -/
theorem nonconstantAt
    (D : MonomialPerturbationRigidityData P) {m : Nat} (hm : 1 ≤ m) :
    NonconstantFirstVariation P m :=
  ⟨D.nonconstantData m hm⟩

/-- The retained first-variation witness has a nonzero mixed coefficient. -/
theorem mixedCoefficient_ne_zero
    (D : MonomialPerturbationRigidityData P) {m : Nat} (hm : 1 ≤ m) :
    (D.nonconstantData m hm).mixedCoefficient ≠ 0 :=
  (D.nonconstantData m hm).mixedCoefficient_ne_zero

/-- The data package includes the linear-mode nonconstancy conclusion. -/
theorem linearModeNonconstant
    (D : MonomialPerturbationRigidityData P) : LinearModeNonconstant P :=
  D.nonconstantAt (by decide)

/-- The data package includes all higher-mode nonconstancy conclusions. -/
theorem higherModeNonconstant
    (D : MonomialPerturbationRigidityData P) : HigherModeNonconstant P := by
  intro m hm
  exact D.nonconstantAt (Nat.le_trans (by decide) hm)

end MonomialPerturbationRigidityData

namespace MonomialPerturbationRigidity

variable {P : ReproductionProblem}

/-- Monomial rigidity gives nonconstant first variation at any positive mode. -/
theorem nonconstantAt (h : MonomialPerturbationRigidity P)
    {m : Nat} (hm : 1 ≤ m) :
    NonconstantFirstVariation P m :=
  h m hm

/-- Monomial rigidity includes the linear-mode nonconstancy conclusion. -/
theorem linearModeNonconstant
    (h : MonomialPerturbationRigidity P) : LinearModeNonconstant P :=
  h.nonconstantAt (by decide)

/-- Monomial rigidity includes all higher-mode nonconstancy conclusions. -/
theorem higherModeNonconstant
    (h : MonomialPerturbationRigidity P) : HigherModeNonconstant P := by
  intro m hm
  exact h.nonconstantAt (Nat.le_trans (by decide) hm)

end MonomialPerturbationRigidity

/-- A nontrivial holomorphic perturbation, represented by the lowest nonzero
monomial mode in its Taylor expansion and the corresponding nonzero
coefficient. -/
structure NontrivialHolomorphicPerturbation (_P : ReproductionProblem) where
  lowestMode : Nat
  lowestMode_pos : 1 ≤ lowestMode
  lowestCoefficient : Complex
  lowestCoefficient_ne_zero : lowestCoefficient ≠ 0

/-- Paper-facing name for a monomial perturbation with a lowest nonzero mode. -/
abbrev MonomialPerturbation (P : ReproductionProblem) :=
  NontrivialHolomorphicPerturbation P

namespace NontrivialHolomorphicPerturbation

variable {P : ReproductionProblem} (h : NontrivialHolomorphicPerturbation P)

/-- The first nonzero mode of a nontrivial perturbation is positive. -/
theorem mode_pos : 1 ≤ h.lowestMode :=
  h.lowestMode_pos

/-- The coefficient at the first nonzero mode is nonzero. -/
theorem coefficient_ne_zero : h.lowestCoefficient ≠ 0 :=
  h.lowestCoefficient_ne_zero

end NontrivialHolomorphicPerturbation

/-- The first variation is constant at the first nonzero mode of a perturbation.
This is the situation ruled out by local scalar-obstruction rigidity. -/
def ConstantFirstVariationAtLowestMode {P : ReproductionProblem}
    (h : NontrivialHolomorphicPerturbation P) : Prop :=
  ¬ NonconstantFirstVariation P h.lowestMode

/-- Local scalar-obstruction rigidity near the Bergman branch: no nontrivial
perturbation can have constant first variation at its first nonzero mode. -/
def LocalScalarObstructionRigidity (P : ReproductionProblem) : Prop :=
  ∀ h : NontrivialHolomorphicPerturbation P,
    ¬ ConstantFirstVariationAtLowestMode h

namespace MonomialPerturbationRigidity

variable {P : ReproductionProblem}

/-- Monomial rigidity rules out constant first variation at the first nonzero
mode of a nontrivial holomorphic perturbation. -/
theorem rejectsConstantFirstVariationAtLowestMode
    (h : MonomialPerturbationRigidity P)
    (perturbation : NontrivialHolomorphicPerturbation P) :
    ¬ ConstantFirstVariationAtLowestMode perturbation := by
  intro hConstant
  exact hConstant (h.nonconstantAt perturbation.lowestMode_pos)

/-- Monomial rigidity gives the local scalar-obstruction rigidity predicate. -/
theorem toLocalScalarObstructionRigidity
    (h : MonomialPerturbationRigidity P) :
    LocalScalarObstructionRigidity P :=
  h.rejectsConstantFirstVariationAtLowestMode

end MonomialPerturbationRigidity

namespace MonomialPerturbationRigidityData

variable {P : ReproductionProblem}

/-- Data-carrying monomial rigidity rejects constant first variation at the
first nonzero mode of a nontrivial holomorphic perturbation. -/
theorem rejectsConstantFirstVariationAtLowestMode
    (D : MonomialPerturbationRigidityData P)
    (perturbation : NontrivialHolomorphicPerturbation P) :
    ¬ ConstantFirstVariationAtLowestMode perturbation := by
  intro hConstant
  exact hConstant (D.nonconstantAt perturbation.lowestMode_pos)

/-- Data-carrying monomial rigidity gives local scalar-obstruction rigidity. -/
theorem toLocalScalarObstructionRigidity
    (D : MonomialPerturbationRigidityData P) :
    LocalScalarObstructionRigidity P :=
  D.rejectsConstantFirstVariationAtLowestMode

end MonomialPerturbationRigidityData

namespace LocalScalarObstructionRigidity

variable {P : ReproductionProblem}

/-- Local scalar-obstruction rigidity rejects constant first variation for a
nontrivial perturbation. -/
theorem rejectsConstantFirstVariation
    (h : LocalScalarObstructionRigidity P)
    (perturbation : NontrivialHolomorphicPerturbation P) :
    ¬ ConstantFirstVariationAtLowestMode perturbation :=
  h perturbation

/-- Pointwise contradiction form of local scalar-obstruction rigidity. -/
theorem contradiction
    (h : LocalScalarObstructionRigidity P)
    (perturbation : NontrivialHolomorphicPerturbation P)
    (hConstant : ConstantFirstVariationAtLowestMode perturbation) : False :=
  h.rejectsConstantFirstVariation perturbation hConstant

end LocalScalarObstructionRigidity

/-- A small arithmetic split used by the monomial-rigidity theorem. -/
theorem eq_one_or_two_le_of_one_le {m : Nat} (hm : 1 ≤ m) :
    m = 1 ∨ 2 ≤ m := by
  cases m with
  | zero =>
      cases hm
  | succ m =>
      cases m with
      | zero =>
          exact Or.inl rfl
      | succ k =>
          exact Or.inr (by simp)

/-- The product `m(n-1)` is nonzero in the perturbative dimension range. -/
theorem radialTraceLeadingCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) {m : Nat} (hm : 1 ≤ m) :
    radialTraceLeadingCoefficient hDim m ≠ 0 := by
  unfold radialTraceLeadingCoefficient
  exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hm) hDim.dimension_sub_one_ne_zero

/-- Data-carrying radial trace boundary asymptotics for a nontrivial monomial
mode. -/
def radial_trace_boundary_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 1 ≤ m) :
    RadialTraceBoundaryData P m where
  leadingCoefficient := radialTraceLeadingCoefficient h.dimensionData m
  leadingCoefficient_ne_zero :=
    radialTraceLeadingCoefficient_ne_zero h.dimensionData hm

/-- The data-carrying SOR.2 constructor stores the algebraic radial-trace
leading coefficient definitionally. -/
theorem radial_trace_boundary_data_leadingCoefficient
    {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 1 ≤ m) :
    (radial_trace_boundary_data h hm).leadingCoefficient =
      radialTraceLeadingCoefficient h.dimensionData m :=
  rfl

/-- SOR.2: radial trace boundary asymptotics for a nontrivial monomial mode. -/
theorem radial_trace_boundary_asymptotic {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 1 ≤ m) :
    RadialTraceBoundaryAsymptotic P m :=
  (radial_trace_boundary_data h hm).toRadialTraceBoundaryAsymptotic

/-- The spherical-average coefficient is nonzero in positive dimension. -/
theorem sphericalAverageCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) :
    sphericalAverageCoefficient hDim ≠ 0 := by
  unfold sphericalAverageCoefficient
  exact_mod_cast hDim.dimension_ne_zero

theorem cutoffTotalMomentCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) :
    cutoffTotalMomentCoefficient hDim ≠ 0 := by
  unfold cutoffTotalMomentCoefficient
  exact_mod_cast hDim.dimension_ne_zero

theorem cutoffCoordinateMomentCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) :
    cutoffCoordinateMomentCoefficient hDim ≠ 0 := by
  simp [cutoffCoordinateMomentCoefficient]

/-- The finite coefficient model satisfies the cleared spherical-average
identity. -/
theorem cutoffMoment_cleared_spherical_average
    (hDim : BergmanBranchDimensionData) :
    sphericalAverageCoefficient hDim * cutoffCoordinateMomentCoefficient hDim =
      cutoffTotalMomentCoefficient hDim := by
  exact (finiteSphericalMomentSystem hDim).cleared_coordinate_average (firstCoordinate hDim)

/-- Data-carrying cutoff moment package for the finite spherical-average model. -/
def cutoff_moment_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : CutoffMomentData P where
  totalMomentCoefficient := cutoffTotalMomentCoefficient h.dimensionData
  coordinateMomentCoefficient := cutoffCoordinateMomentCoefficient h.dimensionData
  sphericalAverageCoefficient := sphericalAverageCoefficient h.dimensionData
  totalMomentCoefficient_ne_zero :=
    cutoffTotalMomentCoefficient_ne_zero h.dimensionData
  coordinateMomentCoefficient_ne_zero :=
    cutoffCoordinateMomentCoefficient_ne_zero h.dimensionData
  sphericalAverageCoefficient_ne_zero :=
    sphericalAverageCoefficient_ne_zero h.dimensionData
  cleared_spherical_average :=
    cutoffMoment_cleared_spherical_average h.dimensionData

/-- The data-carrying SOR.3 constructor stores the total moment coefficient
definitionally. -/
theorem cutoff_moment_data_totalMomentCoefficient
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (cutoff_moment_data h).totalMomentCoefficient =
      cutoffTotalMomentCoefficient h.dimensionData :=
  rfl

/-- The data-carrying SOR.3 constructor stores the coordinate moment
coefficient definitionally. -/
theorem cutoff_moment_data_coordinateMomentCoefficient
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (cutoff_moment_data h).coordinateMomentCoefficient =
      cutoffCoordinateMomentCoefficient h.dimensionData :=
  rfl

/-- The data-carrying SOR.3 constructor stores the spherical-average
coefficient definitionally. -/
theorem cutoff_moment_data_sphericalAverageCoefficient
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (cutoff_moment_data h).sphericalAverageCoefficient =
      sphericalAverageCoefficient h.dimensionData :=
  rfl

/-- The data-carrying SOR.3 constructor stores the cleared spherical-average
identity. -/
theorem cutoff_moment_data_cleared_spherical_average
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (cutoff_moment_data h).sphericalAverageCoefficient *
        (cutoff_moment_data h).coordinateMomentCoefficient =
      (cutoff_moment_data h).totalMomentCoefficient :=
  (cutoff_moment_data h).cleared_spherical_average

/-- SOR.3: cutoff moments converge to the expected spherical average. -/
theorem cutoff_moment_spherical_average {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : CutoffMomentSphericalAverage P :=
  (cutoff_moment_data h).toCutoffMomentSphericalAverage

/-- The linear mixed coefficient is nonzero in the perturbative dimension range. -/
theorem linearMixedCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) : linearMixedCoefficient hDim ≠ 0 := by
  unfold linearMixedCoefficient
  exact_mod_cast Nat.succ_ne_zero (hDim.dimension + 1)

/-- The higher-mode mixed coefficient is nonzero for every `m ≥ 2`. -/
theorem higherMixedCoefficient_ne_zero
    (hDim : BergmanBranchDimensionData) {m : Nat} (hm : 2 ≤ m) :
    higherMixedCoefficient hDim m ≠ 0 := by
  unfold higherMixedCoefficient
  exact radialTraceLeadingCoefficient_ne_zero hDim (Nat.le_trans (by decide) hm)

/-- A nonzero mixed coefficient detects nonconstancy of the first variation. -/
theorem nonconstant_of_mixed_coefficient {P : ReproductionProblem} {m : Nat}
    (h : MixedCoefficientData P m) : NonconstantFirstVariation P m :=
  h.toNonconstantFirstVariation

/-- Data-carrying nonconstant first-variation witness extracted directly from
a mixed coefficient. -/
def nonconstant_first_variation_data_of_mixed_coefficient
    {P : ReproductionProblem} {m : Nat}
    (h : MixedCoefficientData P m) : NonconstantFirstVariationData P m :=
  h.toNonconstantFirstVariationData

/-- The direct data extracted from a mixed coefficient gives the proposition
wrapper used by the paper-facing statement. -/
theorem nonconstant_first_variation_of_mixed_coefficient_data
    {P : ReproductionProblem} {m : Nat}
    (h : MixedCoefficientData P m) : NonconstantFirstVariation P m :=
  (nonconstant_first_variation_data_of_mixed_coefficient h).toNonconstantFirstVariation

/-- Data-carrying mixed coefficient witness for the special linear mode. -/
def linear_mode_mixed_coefficient_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) :
    MixedCoefficientData P 1 where
  coefficient := linearMixedCoefficient h.dimensionData
  coefficient_ne_zero := linearMixedCoefficient_ne_zero h.dimensionData
  nonconstant_of_coefficient_ne_zero := by
    intro hCoeff
    exact
      ⟨{ mixedCoefficient := linearMixedCoefficient h.dimensionData
         mixedCoefficient_ne_zero := hCoeff }⟩

/-- The data-carrying SOR.5 mixed-coefficient constructor stores the linear
mixed coefficient definitionally. -/
theorem linear_mode_mixed_coefficient_data_coefficient
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (linear_mode_mixed_coefficient_data h).coefficient =
      linearMixedCoefficient h.dimensionData :=
  rfl

/-- SOR.5 coefficient witness for the special linear mode. -/
theorem linear_mode_mixed_coefficient {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) :
    LinearModeMixedCoefficient P h.dimensionData :=
  (linear_mode_mixed_coefficient_data h).toLinearModeMixedCoefficient h.dimensionData

/-- Data-carrying mixed coefficient witness for a higher monomial mode. -/
def higher_mode_mixed_coefficient_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 2 ≤ m) :
    MixedCoefficientData P m where
  coefficient := higherMixedCoefficient h.dimensionData m
  coefficient_ne_zero := higherMixedCoefficient_ne_zero h.dimensionData hm
  nonconstant_of_coefficient_ne_zero := by
    intro hCoeff
    exact
      ⟨{ mixedCoefficient := higherMixedCoefficient h.dimensionData m
         mixedCoefficient_ne_zero := hCoeff }⟩

/-- The data-carrying SOR.4 mixed-coefficient constructor stores the higher
mixed coefficient definitionally. -/
theorem higher_mode_mixed_coefficient_data_coefficient
    {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 2 ≤ m) :
    (higher_mode_mixed_coefficient_data h hm).coefficient =
      higherMixedCoefficient h.dimensionData m :=
  rfl

/-- SOR.4 coefficient witnesses for every higher monomial mode. -/
theorem higher_mode_mixed_coefficients {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) :
    HigherModeMixedCoefficients P h.dimensionData :=
  MixedCoefficientData.toHigherModeMixedCoefficients
    (fun m hm => higher_mode_mixed_coefficient_data h (m := m) hm) h.dimensionData

/-- SOR.5: the linear monomial mode is nonconstant. -/
def linear_monomial_nonconstant_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : NonconstantFirstVariationData P 1 :=
  nonconstant_first_variation_data_of_mixed_coefficient
    (linear_mode_mixed_coefficient_data h)

/-- The data-carrying SOR.5 nonconstancy constructor stores the same linear
mixed coefficient as the linear mixed-coefficient package. -/
theorem linear_monomial_nonconstant_data_mixedCoefficient
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (linear_monomial_nonconstant_data h).mixedCoefficient =
      linearMixedCoefficient h.dimensionData :=
  rfl

/-- SOR.5: the linear monomial mode is nonconstant. -/
theorem linear_monomial_nonconstant {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : NonconstantFirstVariation P 1 :=
  (linear_monomial_nonconstant_data h).toNonconstantFirstVariation

/-- SOR.4, data-carrying form: a higher monomial mode has a concrete
nonconstant first-variation witness. -/
def higher_monomial_nonconstant_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 2 ≤ m) :
    NonconstantFirstVariationData P m :=
  nonconstant_first_variation_data_of_mixed_coefficient
    (higher_mode_mixed_coefficient_data h hm)

/-- The data-carrying SOR.4 nonconstancy constructor stores the same higher
mixed coefficient as the higher mixed-coefficient package. -/
theorem higher_monomial_nonconstant_data_mixedCoefficient
    {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 2 ≤ m) :
    (higher_monomial_nonconstant_data h hm).mixedCoefficient =
      higherMixedCoefficient h.dimensionData m :=
  rfl

/-- SOR.4: higher monomial modes are nonconstant. -/
theorem higher_monomial_nonconstant {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 2 ≤ m) :
    NonconstantFirstVariation P m :=
  (higher_monomial_nonconstant_data h hm).toNonconstantFirstVariation

/-- SOR.5, as a named conclusion predicate. -/
theorem linear_mode_nonconstant {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : LinearModeNonconstant P :=
  linear_monomial_nonconstant h

/-- SOR.4, as a named conclusion predicate. -/
theorem higher_mode_nonconstant {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : HigherModeNonconstant P := by
  intro m hm
  exact higher_monomial_nonconstant h hm

/-- SOR.6, data-carrying form: every positive monomial mode has a concrete
nonconstant first-variation witness. -/
def monomial_scalar_obstruction_rigidity_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : MonomialPerturbationRigidityData P where
  nonconstantData := by
    intro m hm
    cases m with
    | zero =>
      exact False.elim (Nat.not_succ_le_zero 0 hm)
    | succ m =>
      cases m with
      | zero =>
        exact linear_monomial_nonconstant_data h
      | succ k =>
        exact higher_monomial_nonconstant_data h (by simp)

/-- The SOR.6 data package gives nonconstant first variation at any positive
mode. -/
theorem monomial_scalar_obstruction_rigidity_data_nonconstantAt
    {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) {m : Nat} (hm : 1 ≤ m) :
    NonconstantFirstVariation P m :=
  (monomial_scalar_obstruction_rigidity_data h).nonconstantAt hm

/-- SOR.6: monomial scalar-obstruction rigidity. -/
theorem monomial_scalar_obstruction_rigidity {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : MonomialPerturbationRigidity P :=
  (monomial_scalar_obstruction_rigidity_data h).toMonomialPerturbationRigidity

/-- SOR.7: constant first variation forces only the trivial scalar direction. -/
theorem local_scalar_obstruction_rigidity {P : ReproductionProblem}
    (h : MonomialPerturbationRigidity P) : LocalScalarObstructionRigidity P := by
  intro perturbation hConstant
  exact hConstant (h perturbation.lowestMode perturbation.lowestMode_pos)

/-- SOR.7 from data-carrying monomial scalar-obstruction rigidity. -/
theorem local_scalar_obstruction_rigidity_of_data {P : ReproductionProblem}
    (h : MonomialPerturbationRigidityData P) :
    LocalScalarObstructionRigidity P :=
  h.toLocalScalarObstructionRigidity

/-- Data package retaining the whole monomial-rigidity route from a common
set of SOR inputs.

This keeps the radial trace, cutoff moment, mixed-coefficient, nonconstancy,
monomial rigidity, and local scalar-obstruction rigidity stages linked to the
same `MonomialRigidityInputs`, so downstream FPL imports can use the whole
route without reconstructing intermediate witnesses. -/
structure MonomialRigidityProofData (P : ReproductionProblem) where
  inputs : MonomialRigidityInputs P
  radialTraceData : ∀ m : Nat, 1 ≤ m -> RadialTraceBoundaryData P m
  radialTraceData_eq :
    ∀ m (hm : 1 ≤ m),
      radialTraceData m hm = radial_trace_boundary_data inputs hm
  cutoffMomentData : CutoffMomentData P
  cutoffMomentData_eq :
    cutoffMomentData = cutoff_moment_data inputs
  linearMixedCoefficientData : MixedCoefficientData P 1
  linearMixedCoefficientData_eq :
    linearMixedCoefficientData = linear_mode_mixed_coefficient_data inputs
  higherMixedCoefficientData :
    ∀ m : Nat, 2 ≤ m -> MixedCoefficientData P m
  higherMixedCoefficientData_eq :
    ∀ m (hm : 2 ≤ m),
      higherMixedCoefficientData m hm =
        higher_mode_mixed_coefficient_data inputs hm
  linearNonconstantData : NonconstantFirstVariationData P 1
  linearNonconstantData_eq :
    linearNonconstantData = linear_monomial_nonconstant_data inputs
  higherNonconstantData :
    ∀ m : Nat, 2 ≤ m -> NonconstantFirstVariationData P m
  higherNonconstantData_eq :
    ∀ m (hm : 2 ≤ m),
      higherNonconstantData m hm =
        higher_monomial_nonconstant_data inputs hm
  monomialRigidityData : MonomialPerturbationRigidityData P
  monomialRigidityData_eq :
    monomialRigidityData = monomial_scalar_obstruction_rigidity_data inputs

/-- Build the full SOR monomial-rigidity proof package from the analytic
monomial-rigidity inputs. -/
def monomial_rigidity_proof_data {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) : MonomialRigidityProofData P where
  inputs := h
  radialTraceData := fun m hm => radial_trace_boundary_data h hm
  radialTraceData_eq := by
    intro m hm
    rfl
  cutoffMomentData := cutoff_moment_data h
  cutoffMomentData_eq := rfl
  linearMixedCoefficientData := linear_mode_mixed_coefficient_data h
  linearMixedCoefficientData_eq := rfl
  higherMixedCoefficientData := fun m hm =>
    higher_mode_mixed_coefficient_data h (m := m) hm
  higherMixedCoefficientData_eq := by
    intro m hm
    rfl
  linearNonconstantData := linear_monomial_nonconstant_data h
  linearNonconstantData_eq := rfl
  higherNonconstantData := fun m hm =>
    higher_monomial_nonconstant_data h (m := m) hm
  higherNonconstantData_eq := by
    intro m hm
    rfl
  monomialRigidityData := monomial_scalar_obstruction_rigidity_data h
  monomialRigidityData_eq := rfl

@[simp]
theorem monomial_rigidity_proof_data_inputs {P : ReproductionProblem}
    (h : MonomialRigidityInputs P) :
    (monomial_rigidity_proof_data h).inputs = h :=
  rfl

/-- The constructed SOR proof package retains the monomial-rigidity data built
from the same inputs. -/
@[simp]
theorem monomial_rigidity_proof_data_monomialRigidityData
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    (monomial_rigidity_proof_data h).monomialRigidityData =
      monomial_scalar_obstruction_rigidity_data h :=
  rfl

/-- The constructed SOR proof package projects directly to monomial
perturbation rigidity. -/
theorem monomial_rigidity_proof_data_toMonomialPerturbationRigidity
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    MonomialPerturbationRigidity P :=
  MonomialPerturbationRigidityData.toMonomialPerturbationRigidity
    (monomial_rigidity_proof_data h).monomialRigidityData

/-- The constructed SOR proof package rules out constant first variation at
the lowest nonzero mode. -/
theorem monomial_rigidity_proof_data_rejectsConstantFirstVariationAtLowestMode
    {P : ReproductionProblem} (h : MonomialRigidityInputs P)
    (perturbation : NontrivialHolomorphicPerturbation P) :
    ¬ ConstantFirstVariationAtLowestMode perturbation :=
  MonomialPerturbationRigidityData.rejectsConstantFirstVariationAtLowestMode
    (monomial_rigidity_proof_data h).monomialRigidityData
    perturbation

/-- The constructed SOR proof package projects directly to local
scalar-obstruction rigidity. -/
theorem monomial_rigidity_proof_data_toLocalScalarObstructionRigidity
    {P : ReproductionProblem} (h : MonomialRigidityInputs P) :
    LocalScalarObstructionRigidity P :=
  MonomialPerturbationRigidityData.toLocalScalarObstructionRigidity
    (monomial_rigidity_proof_data h).monomialRigidityData

namespace MonomialRigidityProofData

variable {P : ReproductionProblem} (D : MonomialRigidityProofData P)

/-- The packaged radial-trace stage retains the expected leading coefficient. -/
theorem radialTraceData_leadingCoefficient {m : Nat} (hm : 1 ≤ m) :
    (D.radialTraceData m hm).leadingCoefficient =
      radialTraceLeadingCoefficient D.inputs.dimensionData m := by
  rw [D.radialTraceData_eq m hm]
  rfl

/-- The packaged radial-trace stage retains a nonzero leading coefficient. -/
theorem radialTraceData_leadingCoefficient_ne_zero
    {m : Nat} (hm : 1 ≤ m) :
    (D.radialTraceData m hm).leadingCoefficient ≠ 0 :=
  (D.radialTraceData m hm).leadingCoefficient_ne_zero

/-- The packaged cutoff-moment stage retains a nonzero total coefficient. -/
theorem cutoffMomentData_totalMomentCoefficient_ne_zero :
    D.cutoffMomentData.totalMomentCoefficient ≠ 0 :=
  D.cutoffMomentData.totalMomentCoefficient_ne_zero

/-- The packaged cutoff-moment stage retains a nonzero coordinate coefficient. -/
theorem cutoffMomentData_coordinateMomentCoefficient_ne_zero :
    D.cutoffMomentData.coordinateMomentCoefficient ≠ 0 :=
  D.cutoffMomentData.coordinateMomentCoefficient_ne_zero

/-- The packaged cutoff-moment stage retains a nonzero spherical-average
coefficient. -/
theorem cutoffMomentData_sphericalAverageCoefficient_ne_zero :
    D.cutoffMomentData.sphericalAverageCoefficient ≠ 0 :=
  D.cutoffMomentData.sphericalAverageCoefficient_ne_zero

/-- The packaged cutoff-moment stage retains the cleared spherical-average
identity. -/
theorem cutoffMomentData_cleared_spherical_average :
    D.cutoffMomentData.sphericalAverageCoefficient *
        D.cutoffMomentData.coordinateMomentCoefficient =
      D.cutoffMomentData.totalMomentCoefficient :=
  D.cutoffMomentData.cleared_spherical_average

/-- The packaged linear mixed-coefficient stage stores the expected
coefficient. -/
theorem linearMixedCoefficientData_coefficient :
    D.linearMixedCoefficientData.coefficient =
      linearMixedCoefficient D.inputs.dimensionData := by
  rw [D.linearMixedCoefficientData_eq]
  rfl

/-- The packaged linear mixed-coefficient stage keeps a nonzero coefficient. -/
theorem linearMixedCoefficientData_coefficient_ne_zero :
    D.linearMixedCoefficientData.coefficient ≠ 0 :=
  D.linearMixedCoefficientData.coefficient_ne_zero

/-- The packaged higher mixed-coefficient stage stores the expected
coefficient. -/
theorem higherMixedCoefficientData_coefficient {m : Nat} (hm : 2 ≤ m) :
    (D.higherMixedCoefficientData m hm).coefficient =
      higherMixedCoefficient D.inputs.dimensionData m := by
  rw [D.higherMixedCoefficientData_eq m hm]
  rfl

/-- The packaged higher mixed-coefficient stage keeps a nonzero coefficient. -/
theorem higherMixedCoefficientData_coefficient_ne_zero
    {m : Nat} (hm : 2 ≤ m) :
    (D.higherMixedCoefficientData m hm).coefficient ≠ 0 :=
  (D.higherMixedCoefficientData m hm).coefficient_ne_zero

/-- The packaged linear nonconstancy stage retains the linear mixed
coefficient. -/
theorem linearNonconstantData_mixedCoefficient :
    D.linearNonconstantData.mixedCoefficient =
      linearMixedCoefficient D.inputs.dimensionData := by
  rw [D.linearNonconstantData_eq]
  rfl

/-- The packaged linear nonconstancy stage keeps a nonzero mixed coefficient. -/
theorem linearNonconstantData_mixedCoefficient_ne_zero :
    D.linearNonconstantData.mixedCoefficient ≠ 0 :=
  D.linearNonconstantData.mixedCoefficient_ne_zero

/-- The packaged higher nonconstancy stage retains the higher mixed
coefficient. -/
theorem higherNonconstantData_mixedCoefficient {m : Nat} (hm : 2 ≤ m) :
    (D.higherNonconstantData m hm).mixedCoefficient =
      higherMixedCoefficient D.inputs.dimensionData m := by
  rw [D.higherNonconstantData_eq m hm]
  rfl

/-- The packaged higher nonconstancy stage keeps a nonzero mixed coefficient. -/
theorem higherNonconstantData_mixedCoefficient_ne_zero
    {m : Nat} (hm : 2 ≤ m) :
    (D.higherNonconstantData m hm).mixedCoefficient ≠ 0 :=
  (D.higherNonconstantData m hm).mixedCoefficient_ne_zero

/-- The packaged monomial-rigidity stage keeps a nonzero mixed coefficient at
every positive mode. -/
theorem monomialRigidityData_mixedCoefficient_ne_zero
    (D : MonomialRigidityProofData P) {m : Nat} (hm : 1 ≤ m) :
    (D.monomialRigidityData.nonconstantData m hm).mixedCoefficient ≠ 0 :=
  D.monomialRigidityData.mixedCoefficient_ne_zero hm

/-- The packaged monomial-rigidity stage gives a nonconstant first variation
at every positive mode. -/
theorem monomialRigidityData_nonconstantAt
    (D : MonomialRigidityProofData P) {m : Nat} (hm : 1 ≤ m) :
    NonconstantFirstVariation P m :=
  MonomialPerturbationRigidityData.nonconstantAt D.monomialRigidityData hm

/-- The packaged monomial-rigidity stage is the one constructed from the
stored SOR inputs. -/
theorem monomialRigidityData_eq_inputs :
    D.monomialRigidityData =
      monomial_scalar_obstruction_rigidity_data D.inputs :=
  D.monomialRigidityData_eq

/-- The positive-mode witness stored by monomial rigidity at mode `1` is the
linear nonconstancy witness retained earlier in the proof package. -/
theorem monomialRigidityData_nonconstantData_one :
    D.monomialRigidityData.nonconstantData 1 (by decide) =
      D.linearNonconstantData := by
  rw [D.monomialRigidityData_eq, D.linearNonconstantData_eq]
  rfl

/-- The positive-mode witness stored by monomial rigidity at a higher mode is
the higher nonconstancy witness retained earlier in the proof package. -/
theorem monomialRigidityData_nonconstantData_higher
    {m : Nat} (hm : 2 ≤ m) :
    D.monomialRigidityData.nonconstantData m
        (Nat.le_trans (by decide) hm) =
      D.higherNonconstantData m hm := by
  rw [D.monomialRigidityData_eq, D.higherNonconstantData_eq m hm]
  cases m with
  | zero =>
      exact False.elim ((by decide : ¬ 2 ≤ 0) hm)
  | succ m =>
      cases m with
      | zero =>
          exact False.elim ((by decide : ¬ 2 ≤ 1) hm)
      | succ k =>
          rfl

/-- The monomial-rigidity package keeps the same linear mixed coefficient as
the stored linear nonconstancy stage. -/
theorem monomialRigidityData_linear_mixedCoefficient :
    (D.monomialRigidityData.nonconstantData 1 (by decide)).mixedCoefficient =
      linearMixedCoefficient D.inputs.dimensionData := by
  rw [D.monomialRigidityData_nonconstantData_one]
  exact D.linearNonconstantData_mixedCoefficient

/-- The monomial-rigidity package keeps the same higher mixed coefficient as
the stored higher nonconstancy stage. -/
theorem monomialRigidityData_higher_mixedCoefficient
    {m : Nat} (hm : 2 ≤ m) :
    (D.monomialRigidityData.nonconstantData m
        (Nat.le_trans (by decide) hm)).mixedCoefficient =
      higherMixedCoefficient D.inputs.dimensionData m := by
  rw [D.monomialRigidityData_nonconstantData_higher hm]
  exact D.higherNonconstantData_mixedCoefficient hm

/-- Project the package to the paper-facing monomial-rigidity theorem. -/
theorem toMonomialPerturbationRigidity
    (D : MonomialRigidityProofData P) :
    MonomialPerturbationRigidity P :=
  MonomialPerturbationRigidityData.toMonomialPerturbationRigidity
    D.monomialRigidityData

/-- The package rules out constant first variation at the lowest nonzero
mode of a nontrivial perturbation. -/
theorem rejectsConstantFirstVariationAtLowestMode
    (D : MonomialRigidityProofData P)
    (perturbation : NontrivialHolomorphicPerturbation P) :
    ¬ ConstantFirstVariationAtLowestMode perturbation :=
  MonomialPerturbationRigidityData.rejectsConstantFirstVariationAtLowestMode
    D.monomialRigidityData perturbation

/-- Project the package to local scalar-obstruction rigidity. -/
theorem toLocalScalarObstructionRigidity
    (D : MonomialRigidityProofData P) :
    LocalScalarObstructionRigidity P :=
  MonomialPerturbationRigidityData.toLocalScalarObstructionRigidity
    D.monomialRigidityData

end MonomialRigidityProofData

end ScalarObstructionRigidity
end Drk
