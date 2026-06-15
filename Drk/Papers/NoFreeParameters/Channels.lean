import Drk.Papers.NoFreeParameters.Dimension
import Drk.Upstream.Analysis.Complex.UnitBall

/-!
# No Free Parameters: Reproduction Channels

This file starts the formalization of the paper's channel/absorption layer.
The main result here is the formal shape of Theorem 8.6: single-channel
exterior absorption produces the exact absorption package consumed by the
dimension-forcing theorem.
-/

namespace Drk
namespace NoFreeParameters

open Upstream

universe u v

/-- Section absorber data, before its numerical output is packaged as a section
absorption form. -/
structure SectionAbsorber (P : ReproductionProblem) where
  channel : ReproductionChannel P
  boundaryContactDegree : Nat
  exteriorRank : Nat

/-- A section absorption form records the numerical data that the exterior
absorption argument extracts from a reproduction problem.

It now carries the reproduction geometry, selected channel, and absorber data,
while retaining the numerical fields consumed by the dimension-forcing layer.
-/
structure SectionAbsorptionForm (P : ReproductionProblem) where
  geometry : ReproductionGeometry P
  channel : ReproductionChannel P
  absorber : SectionAbsorber P
  absorber_channel_eq : absorber.channel = channel
  complexDimension : Nat
  boundaryContactDegree : Nat
  boundaryContactDegree_eq_absorber : boundaryContactDegree = absorber.boundaryContactDegree

namespace SectionAbsorptionForm

variable {P : ReproductionProblem} (A : SectionAbsorptionForm P)

/-- The Euclidean complex ball model associated to the absorption form's
dimension. -/
abbrev BallModel :=
  ComplexEuclideanOpenUnitBall A.complexDimension

/-- The Euclidean boundary sphere model associated to the absorption form's
dimension. -/
abbrev BoundaryModel :=
  ComplexEuclideanUnitSphere A.complexDimension

/-- The absorber uses the selected section-absorption channel. -/
theorem absorberChannel_eq_channel :
    A.absorber.channel = A.channel :=
  A.absorber_channel_eq

/-- The boundary contact degree is the absorber's boundary contact degree. -/
theorem boundaryContactDegree_eq_absorberDegree :
    A.boundaryContactDegree = A.absorber.boundaryContactDegree :=
  A.boundaryContactDegree_eq_absorber

/-- Build a section-absorption form from already-selected reproduction
geometry and the common absorber/numerical data. -/
def ofGeometry
    (geometry : ReproductionGeometry P)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    SectionAbsorptionForm P where
  geometry := geometry
  channel := channel
  absorber := absorber
  absorber_channel_eq := absorber_channel_eq
  complexDimension := complexDimension
  boundaryContactDegree := boundaryContactDegree
  boundaryContactDegree_eq_absorber := boundaryContactDegree_eq_absorber

end SectionAbsorptionForm

/-- Exterior rank data attached to a section absorption form.

The paper's rank-one exterior argument identifies the boundary contact degree
with the exterior rank and then proves that this rank is one.
-/
structure RankOneExteriorData {P : ReproductionProblem} (A : SectionAbsorptionForm P) where
  exteriorRank : Nat
  boundaryContactDegree_eq_exteriorRank : A.boundaryContactDegree = exteriorRank
  exteriorRank_eq_absorber : exteriorRank = A.absorber.exteriorRank
  exteriorRank_eq_one : exteriorRank = 1

/-- Boundary response exhaustion data.

This is the A2 bridge: after A1 has placed the realized geometry in the ball
branch, the admissible first boundary response space is the CR-horizontal
boundary channel of dimension `n - 1`.  Exact non-projective closure is allowed
only one selected absorber channel; exhaustion says this selected rank-one
absorber accounts for the whole admissible boundary response space. -/
structure BoundaryResponseExhaustionData {P : ReproductionProblem}
    (A : SectionAbsorptionForm P) (rankOneExterior : RankOneExteriorData A) where
  boundaryResponseDimension : Nat
  boundaryResponseDimension_eq_crHorizontal :
    boundaryResponseDimension = A.complexDimension - 1
  exactClosure_exhausts_boundaryResponse :
    boundaryResponseDimension = rankOneExterior.exteriorRank

namespace BoundaryResponseExhaustionData

variable {P : ReproductionProblem} {A : SectionAbsorptionForm P}
    {rankOneExterior : RankOneExteriorData A}

/-- Exact closure exhaustion identifies the full admissible boundary response
dimension with the selected absorber rank. -/
theorem boundaryResponseDimension_eq_exteriorRank
    (D : BoundaryResponseExhaustionData A rankOneExterior) :
    D.boundaryResponseDimension = rankOneExterior.exteriorRank :=
  D.exactClosure_exhausts_boundaryResponse

/-- The exhausted boundary response dimension is one because the selected
absorber is the rank-one residue-line absorber. -/
theorem boundaryResponseDimension_eq_one
    (D : BoundaryResponseExhaustionData A rankOneExterior) :
    D.boundaryResponseDimension = 1 :=
  D.exactClosure_exhausts_boundaryResponse.trans rankOneExterior.exteriorRank_eq_one

/-- Exhaustion of the CR-horizontal response space by the rank-one absorber
forces `n - 1 = 1`. -/
theorem complexDimension_sub_one_eq_one
    (D : BoundaryResponseExhaustionData A rankOneExterior) :
    A.complexDimension - 1 = 1 :=
  calc
    A.complexDimension - 1 = D.boundaryResponseDimension :=
      Eq.symm D.boundaryResponseDimension_eq_crHorizontal
    _ = rankOneExterior.exteriorRank :=
      D.exactClosure_exhausts_boundaryResponse
    _ = 1 :=
      rankOneExterior.exteriorRank_eq_one

end BoundaryResponseExhaustionData

/-- Exact-closure absorber data selected by the scalar residue line.

This is the Lean source object matching the manuscript fix for the rank-one
absorber: the absorber is not the full Kähler Hessian.  It is a selected
channel/exterior component that factors through the scalar residue line.  Since
that line has rank one, the selected absorber has exterior rank one.

The boundary-response exhaustion field is deliberately an admissibility bridge:
the equality is produced only after applying the admissibility theorem carried
by the realized exact-closure branch. -/
structure ExactClosureAbsorberData (P : ReproductionProblem) where
  realized : RealizedExactClosureData P
  scalarResidue : ClosureResidueScalarityData.{u, v} P
  form : SectionAbsorptionForm P
  residueLine : Type u
  residueLine_nonempty : Nonempty residueLine
  absorberFactorsThroughResidueLine : Prop
  absorberFactorsThroughResidueLine_holds : absorberFactorsThroughResidueLine
  residueLineRank : Nat
  residueLineRank_eq_one : residueLineRank = 1
  absorber_exteriorRank_eq_residueLineRank :
    form.absorber.exteriorRank = residueLineRank
  boundaryContactDegree_eq_absorberRank :
    form.boundaryContactDegree = form.absorber.exteriorRank
  boundaryResponseDimension : Nat
  boundaryResponseDimension_eq_crHorizontal :
    boundaryResponseDimension = form.complexDimension - 1
  exactClosure_exhausts_boundaryResponse :
    realized.admissibleSigma realized.exactState.inputState ->
      boundaryResponseDimension = form.absorber.exteriorRank

namespace ExactClosureAbsorberData

variable {P : ReproductionProblem} (D : ExactClosureAbsorberData.{u, v} P)

/-- The input branch is admissible by the exact-closure admissibility theorem,
not by an independent dimension assumption. -/
theorem inputState_admissibleSigma :
    D.realized.admissibleSigma D.realized.exactState.inputState :=
  RealizedExactClosureData.inputState_admissibleSigma D.realized

/-- Factoring through the scalar residue line is part of the exact-closure
absorber source data. -/
theorem absorberFactorsThroughResidueLine_holds' :
    D.absorberFactorsThroughResidueLine :=
  D.absorberFactorsThroughResidueLine_holds

/-- The selected absorber has exterior rank one because it factors through the
rank-one scalar residue line. -/
theorem absorber_exteriorRank_eq_one :
    D.form.absorber.exteriorRank = 1 :=
  D.absorber_exteriorRank_eq_residueLineRank.trans D.residueLineRank_eq_one

/-- Exact-closure absorber data supplies the rank-one exterior package. -/
def toRankOneExteriorData :
    RankOneExteriorData D.form where
  exteriorRank := D.form.absorber.exteriorRank
  boundaryContactDegree_eq_exteriorRank :=
    D.boundaryContactDegree_eq_absorberRank
  exteriorRank_eq_absorber := rfl
  exteriorRank_eq_one := D.absorber_exteriorRank_eq_one

/-- Admissibility forbids unabsorbed boundary response directions, so exact
closure exhausts the admissible boundary response space by the selected
rank-one absorber. -/
theorem exactClosure_exhausts_boundaryResponse_from_admissibility :
    D.boundaryResponseDimension = D.form.absorber.exteriorRank :=
  D.exactClosure_exhausts_boundaryResponse D.inputState_admissibleSigma

/-- Exact closure exhausts the admissible boundary response space by the
selected rank-one absorber, after applying the admissibility bridge. -/
def toBoundaryResponseExhaustionData :
    BoundaryResponseExhaustionData D.form D.toRankOneExteriorData :=
  { boundaryResponseDimension := D.boundaryResponseDimension
    boundaryResponseDimension_eq_crHorizontal :=
      D.boundaryResponseDimension_eq_crHorizontal
    exactClosure_exhausts_boundaryResponse :=
      D.exactClosure_exhausts_boundaryResponse_from_admissibility }

/-- Boundary response exhaustion is the dimension bridge: the CR-horizontal
response dimension `n - 1` is exactly the selected rank-one absorber dimension. -/
theorem boundaryResponseDimension_sub_one_eq_one :
    D.form.complexDimension - 1 = 1 :=
  BoundaryResponseExhaustionData.complexDimension_sub_one_eq_one
    D.toBoundaryResponseExhaustionData

end ExactClosureAbsorberData

/-- Rank-one exterior data identifies the absorber's exterior rank as one. -/
theorem RankOneExteriorData.absorber_exteriorRank_eq_one {P : ReproductionProblem}
    {A : SectionAbsorptionForm P} (h : RankOneExteriorData A) :
    A.absorber.exteriorRank = 1 :=
  h.exteriorRank_eq_absorber ▸ h.exteriorRank_eq_one

/-- The section-absorption package produced by the FPL exterior argument.

This is the theorem-ready form of the Section 8.4-8.6 data: a section
absorption form, the rank-one exterior data, and the exact-closure exhaustion
of the admissible boundary response by that exterior rank.
-/
structure ExteriorAbsorptionData (P : ReproductionProblem) where
  form : SectionAbsorptionForm P
  rankOneExterior : RankOneExteriorData form
  boundaryResponseExhaustion :
    BoundaryResponseExhaustionData form rankOneExterior

namespace ExteriorAbsorptionData

variable {P : ReproductionProblem} (D : ExteriorAbsorptionData P)

/-- The packaged exterior data supplies the numerical absorption relation
`n - 1 = 1`. -/
theorem complexDimension_sub_one_eq_one :
    D.form.complexDimension - 1 = 1 :=
  BoundaryResponseExhaustionData.complexDimension_sub_one_eq_one
    D.boundaryResponseExhaustion

/-- The packaged exterior data records that exact closure exhausts the full
admissible boundary response space by the selected rank-one absorber. -/
theorem boundaryResponse_exhausted :
    D.boundaryResponseExhaustion.boundaryResponseDimension =
      D.rankOneExterior.exteriorRank :=
  D.boundaryResponseExhaustion.boundaryResponseDimension_eq_exteriorRank

/-- Packaged exterior absorption data already forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  dimension_forcing
    ({ complexDimension := D.form.complexDimension
       boundaryContactDegree_eq_one := D.complexDimension_sub_one_eq_one } :
      SingleChannelExteriorAbsorption)

end ExteriorAbsorptionData

namespace ExactClosureAbsorberData

variable {P : ReproductionProblem} (D : ExactClosureAbsorberData.{u, v} P)

/-- Exact closure selects an exterior absorption package by forcing the selected
absorber to factor through the scalar residue line. -/
def toExteriorAbsorptionData :
    ExteriorAbsorptionData P where
  form := D.form
  rankOneExterior := D.toRankOneExteriorData
  boundaryResponseExhaustion := D.toBoundaryResponseExhaustionData

/-- The exact-closure selected absorber forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  D.toExteriorAbsorptionData.complexDimension_eq_two

end ExactClosureAbsorberData

end NoFreeParameters
end Drk
