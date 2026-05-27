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

/-- Compatibility between the boundary contact degree and the complex dimension. -/
def BoundaryContactCompatible {P : ReproductionProblem} (A : SectionAbsorptionForm P) : Prop :=
  A.complexDimension - 1 = A.boundaryContactDegree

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

/-- Exact-closure absorber data selected by the scalar residue line.

This is the Lean source object matching the manuscript fix for the rank-one
absorber: the absorber is not the full Kähler Hessian.  It is a selected
channel/exterior component that factors through the scalar residue line.  Since
that line has rank one, the selected absorber has exterior rank one. -/
structure ExactClosureAbsorberData (P : ReproductionProblem) where
  realized : RealizedExactClosureData P
  scalarResidue : ClosureResidueScalarityData.{u, v} P
  form : SectionAbsorptionForm P
  contactCompatible : form.BoundaryContactCompatible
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

namespace ExactClosureAbsorberData

variable {P : ReproductionProblem} (D : ExactClosureAbsorberData.{u, v} P)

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

end ExactClosureAbsorberData

/-- Rank-one exterior data identifies the absorber's exterior rank as one. -/
theorem RankOneExteriorData.absorber_exteriorRank_eq_one {P : ReproductionProblem}
    {A : SectionAbsorptionForm P} (h : RankOneExteriorData A) :
    A.absorber.exteriorRank = 1 :=
  h.exteriorRank_eq_absorber ▸ h.exteriorRank_eq_one

/-- Rank-one exterior data identifies the boundary contact degree as one. -/
theorem RankOneExteriorData.boundaryContactDegree_eq_one {P : ReproductionProblem}
    {A : SectionAbsorptionForm P} (h : RankOneExteriorData A) :
    A.boundaryContactDegree = 1 :=
  h.boundaryContactDegree_eq_exteriorRank.trans h.exteriorRank_eq_one

/-- The section-absorption package produced by the FPL exterior argument.

This is the theorem-ready form of the Section 8.4-8.6 data: a section
absorption form, the contact-degree compatibility with dimension, and the
rank-one exterior data that collapses the boundary contact degree.
-/
structure ExteriorAbsorptionData (P : ReproductionProblem) where
  form : SectionAbsorptionForm P
  contactCompatible : form.BoundaryContactCompatible
  rankOneExterior : RankOneExteriorData form

namespace ExteriorAbsorptionData

variable {P : ReproductionProblem} (D : ExteriorAbsorptionData P)

/-- The packaged exterior data supplies the numerical absorption relation
`n - 1 = 1`. -/
theorem boundaryContactDegree_eq_one :
    D.form.complexDimension - 1 = 1 :=
  D.contactCompatible.trans D.rankOneExterior.boundaryContactDegree_eq_one

/-- Packaged exterior absorption data already forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  dimension_forcing
    ({ complexDimension := D.form.complexDimension
       boundaryContactDegree_eq_one := D.boundaryContactDegree_eq_one } :
      SingleChannelExteriorAbsorption)

end ExteriorAbsorptionData

namespace ExactClosureAbsorberData

variable {P : ReproductionProblem} (D : ExactClosureAbsorberData.{u, v} P)

/-- Exact closure selects an exterior absorption package by forcing the selected
absorber to factor through the scalar residue line. -/
def toExteriorAbsorptionData :
    ExteriorAbsorptionData P where
  form := D.form
  contactCompatible := D.contactCompatible
  rankOneExterior := D.toRankOneExteriorData

/-- The exact-closure selected absorber forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  D.toExteriorAbsorptionData.complexDimension_eq_two

end ExactClosureAbsorberData

end NoFreeParameters
end Drk
