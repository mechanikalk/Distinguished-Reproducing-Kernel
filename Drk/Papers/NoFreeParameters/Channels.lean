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

/-- Theorem 8.2: reproduction-channel uniqueness collapses the normalization
data to a single channel. -/
theorem reproduction_channel_uniqueness {P : ReproductionProblem}
    (h : ReproductionChannelUnique P) : SingleNormalizationChannel P :=
  h

/-- Theorem 8.2, data-carrying route: a concrete channel selection already
contains the single-channel normalization witness. -/
theorem reproduction_channel_uniqueness_of_selection {P : ReproductionProblem}
    (selection : ChannelSelection P) : SingleNormalizationChannel P :=
  selection.toSingleNormalizationChannel

/-- The concrete selected channel supplied to the data-carrying 8.2 route is
exact. -/
theorem reproduction_channel_uniqueness_of_selection_selectedChannel_exact
    {P : ReproductionProblem}
    (selection : ChannelSelection P) :
    P.Closure selection.channel.normalizedKernel = P.Kernel :=
  selection.selectedChannel_exact

/-- Every reproduction channel agrees with the concrete selected channel
supplied to the data-carrying 8.2 route. -/
theorem reproduction_channel_uniqueness_of_selection_allChannels_eq_selected
    {P : ReproductionProblem}
    (selection : ChannelSelection P) (channel : ReproductionChannel P) :
    channel = selection.channel :=
  selection.allChannels_eq_selected channel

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

/-- Rank-one exterior nilpotence collapses the boundary contact degree to one. -/
def RankOneExteriorNilpotent {P : ReproductionProblem} (A : SectionAbsorptionForm P) : Prop :=
  A.boundaryContactDegree = 1

/-- The absorber uses the selected section-absorption channel. -/
theorem absorberChannel_eq_channel :
    A.absorber.channel = A.channel :=
  A.absorber_channel_eq

/-- The boundary contact degree is the absorber's boundary contact degree. -/
theorem boundaryContactDegree_eq_absorberDegree :
    A.boundaryContactDegree = A.absorber.boundaryContactDegree :=
  A.boundaryContactDegree_eq_absorber

/-- Build a section-absorption form directly from a Bergman kernel identified
with the reproduction kernel.

This constructor keeps the Section 8 absorption package on the same
potential-ready route as the global `CH²` constructors: the geometry field is
the canonical geometry induced by the selected Bergman kernel. -/
noncomputable def ofBergmanKernel
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    SectionAbsorptionForm P where
  geometry := ReproductionGeometry.ofBergmanKernel K hK
  channel := channel
  absorber := absorber
  absorber_channel_eq := absorber_channel_eq
  complexDimension := complexDimension
  boundaryContactDegree := boundaryContactDegree
  boundaryContactDegree_eq_absorber := boundaryContactDegree_eq_absorber

@[simp]
theorem ofBergmanKernel_geometry
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    (ofBergmanKernel K hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber).geometry =
      ReproductionGeometry.ofBergmanKernel K hK :=
  rfl

@[simp]
theorem ofBergmanKernel_channel
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    (ofBergmanKernel K hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber).channel = channel :=
  rfl

/-- The section-absorption form built from a Bergman kernel exposes the
log-diagonal potential formula through its geometry field. -/
theorem ofBergmanKernel_potential_eq_log_kernel_diagonal
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (z : P.Point) :
    (ofBergmanKernel K hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber).geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (ofBergmanKernel K hK channel absorber absorber_channel_eq
    complexDimension boundaryContactDegree
    boundaryContactDegree_eq_absorber).geometry.potential_eq_log_kernel_diagonal z

/-- Build a section-absorption form directly from a Hermitian positive kernel
with strictly positive diagonal. -/
noncomputable def ofHermitianKernel
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    SectionAbsorptionForm P where
  geometry := ReproductionGeometry.ofHermitianKernel K hdiag hK
  channel := channel
  absorber := absorber
  absorber_channel_eq := absorber_channel_eq
  complexDimension := complexDimension
  boundaryContactDegree := boundaryContactDegree
  boundaryContactDegree_eq_absorber := boundaryContactDegree_eq_absorber

@[simp]
theorem ofHermitianKernel_geometry
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree) :
    (ofHermitianKernel K hdiag hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber).geometry =
      ReproductionGeometry.ofHermitianKernel K hdiag hK :=
  rfl

/-- The section-absorption form built from a Hermitian positive kernel exposes
the log-diagonal potential formula through its geometry field. -/
theorem ofHermitianKernel_potential_eq_log_kernel_diagonal
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (z : P.Point) :
    (ofHermitianKernel K hdiag hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber).geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  (ofHermitianKernel K hdiag hK channel absorber absorber_channel_eq
    complexDimension boundaryContactDegree
    boundaryContactDegree_eq_absorber).geometry.potential_eq_log_kernel_diagonal z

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

/-- Paper-facing constructor for the Section 8.5 rank-one exterior package. -/
def rankOneExteriorData {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    RankOneExteriorData A where
  exteriorRank := exteriorRank
  boundaryContactDegree_eq_exteriorRank := boundaryContactDegree_eq_exteriorRank
  exteriorRank_eq_absorber := exteriorRank_eq_absorber
  exteriorRank_eq_one := exteriorRank_eq_one

@[simp]
theorem rankOneExteriorData_exteriorRank {P : ReproductionProblem}
    (A : SectionAbsorptionForm P) (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
      exteriorRank_eq_absorber exteriorRank_eq_one).exteriorRank =
      exteriorRank :=
  rfl

@[simp]
theorem rankOneExteriorData_boundaryContactDegree_eq_exteriorRank
    {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
      exteriorRank_eq_absorber
      exteriorRank_eq_one).boundaryContactDegree_eq_exteriorRank =
      boundaryContactDegree_eq_exteriorRank :=
  rfl

@[simp]
theorem rankOneExteriorData_exteriorRank_eq_absorber
    {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
      exteriorRank_eq_absorber exteriorRank_eq_one).exteriorRank_eq_absorber =
      exteriorRank_eq_absorber :=
  rfl

@[simp]
theorem rankOneExteriorData_exteriorRank_eq_one
    {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
      exteriorRank_eq_absorber exteriorRank_eq_one).exteriorRank_eq_one =
      exteriorRank_eq_one :=
  rfl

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

/-- Theorem 8.5: rank-one exterior data implies exterior nilpotence. -/
theorem rank_one_exterior_nilpotence {P : ReproductionProblem}
    {A : SectionAbsorptionForm P} (h : RankOneExteriorData A) :
    A.RankOneExteriorNilpotent :=
  h.boundaryContactDegree_eq_one

/-- The paper-facing rank-one exterior constructor proves exterior
nilpotence directly. -/
theorem rankOneExteriorData_rank_one_exterior_nilpotence
    {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    A.RankOneExteriorNilpotent :=
  rank_one_exterior_nilpotence
    (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
      exteriorRank_eq_absorber exteriorRank_eq_one)

/-- The paper-facing rank-one exterior constructor identifies the absorber's
exterior rank as one. -/
theorem rankOneExteriorData_absorber_exteriorRank_eq_one
    {P : ReproductionProblem} (A : SectionAbsorptionForm P)
    (exteriorRank : Nat)
    (boundaryContactDegree_eq_exteriorRank :
      A.boundaryContactDegree = exteriorRank)
    (exteriorRank_eq_absorber :
      exteriorRank = A.absorber.exteriorRank)
    (exteriorRank_eq_one : exteriorRank = 1) :
    A.absorber.exteriorRank = 1 :=
  (rankOneExteriorData A exteriorRank boundaryContactDegree_eq_exteriorRank
    exteriorRank_eq_absorber exteriorRank_eq_one).absorber_exteriorRank_eq_one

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

/-- Assemble theorem-ready exterior-absorption data from a section-absorption
form and its two numerical witnesses. -/
def ofSectionAbsorptionForm
    (form : SectionAbsorptionForm P)
    (contactCompatible : form.BoundaryContactCompatible)
    (rankOneExterior : RankOneExteriorData form) :
    ExteriorAbsorptionData P where
  form := form
  contactCompatible := contactCompatible
  rankOneExterior := rankOneExterior

@[simp]
theorem ofSectionAbsorptionForm_form
    (form : SectionAbsorptionForm P)
    (contactCompatible : form.BoundaryContactCompatible)
    (rankOneExterior : RankOneExteriorData form) :
    (ofSectionAbsorptionForm form contactCompatible rankOneExterior).form =
      form :=
  rfl

/-- Assemble theorem-ready exterior-absorption data directly from a Bergman
kernel identified with the reproduction kernel. -/
noncomputable def ofBergmanKernel
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber)) :
    ExteriorAbsorptionData P :=
  ofSectionAbsorptionForm
    (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
      absorber_channel_eq complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber)
    contactCompatible rankOneExterior

@[simp]
theorem ofBergmanKernel_form
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber)) :
    (ofBergmanKernel K hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior).form =
      SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber :=
  rfl

/-- Exterior-absorption data assembled from a Bergman kernel retains the
log-diagonal potential formula through its section-absorption form. -/
theorem ofBergmanKernel_potential_eq_log_kernel_diagonal
    (K : Upstream.BergmanKernel P.Point) (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofBergmanKernel K hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (z : P.Point) :
    (ofBergmanKernel K hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior).form.geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  SectionAbsorptionForm.ofBergmanKernel_potential_eq_log_kernel_diagonal
    K hK channel absorber absorber_channel_eq complexDimension
    boundaryContactDegree boundaryContactDegree_eq_absorber z

/-- Assemble theorem-ready exterior-absorption data directly from a Hermitian
positive kernel with strictly positive diagonal. -/
noncomputable def ofHermitianKernel
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber)) :
    ExteriorAbsorptionData P :=
  ofSectionAbsorptionForm
    (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
      absorber_channel_eq complexDimension boundaryContactDegree
      boundaryContactDegree_eq_absorber)
    contactCompatible rankOneExterior

@[simp]
theorem ofHermitianKernel_form
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber)) :
    (ofHermitianKernel K hdiag hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior).form =
      SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber :=
  rfl

/-- Exterior-absorption data assembled from a Hermitian positive kernel retains
the log-diagonal potential formula through its section-absorption form. -/
theorem ofHermitianKernel_potential_eq_log_kernel_diagonal
    (K : Upstream.HermitianKernel P.Point)
    (hdiag : K.HasStrictlyPositiveDiagonal)
    (hK : P.Kernel = K)
    (channel : ReproductionChannel P)
    (absorber : SectionAbsorber P)
    (absorber_channel_eq : absorber.channel = channel)
    (complexDimension boundaryContactDegree : Nat)
    (boundaryContactDegree_eq_absorber :
      boundaryContactDegree = absorber.boundaryContactDegree)
    (contactCompatible :
      (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
        absorber_channel_eq complexDimension boundaryContactDegree
        boundaryContactDegree_eq_absorber).BoundaryContactCompatible)
    (rankOneExterior :
      RankOneExteriorData
        (SectionAbsorptionForm.ofHermitianKernel K hdiag hK channel absorber
          absorber_channel_eq complexDimension boundaryContactDegree
          boundaryContactDegree_eq_absorber))
    (z : P.Point) :
    (ofHermitianKernel K hdiag hK channel absorber absorber_channel_eq
      complexDimension boundaryContactDegree boundaryContactDegree_eq_absorber
      contactCompatible rankOneExterior).form.geometry.potential z =
      Real.log (Complex.re (P.Kernel z z)) :=
  SectionAbsorptionForm.ofHermitianKernel_potential_eq_log_kernel_diagonal
    K hdiag hK channel absorber absorber_channel_eq complexDimension
    boundaryContactDegree boundaryContactDegree_eq_absorber z

/-- The packaged exterior data supplies rank-one exterior nilpotence. -/
theorem rankOneExteriorNilpotent :
    D.form.RankOneExteriorNilpotent :=
  rank_one_exterior_nilpotence D.rankOneExterior

/-- The packaged exterior data identifies the form's boundary contact degree
as one. -/
theorem formBoundaryContactDegree_eq_one :
    D.form.boundaryContactDegree = 1 :=
  D.rankOneExterior.boundaryContactDegree_eq_one

/-- The packaged exterior data identifies the absorber's boundary contact
degree as one. -/
theorem absorberBoundaryContactDegree_eq_one :
    D.form.absorber.boundaryContactDegree = 1 :=
  D.form.boundaryContactDegree_eq_absorberDegree.symm.trans
    D.formBoundaryContactDegree_eq_one

/-- The packaged exterior data supplies the contact-degree compatibility
relation. -/
theorem contactCompatible_holds :
    D.form.complexDimension - 1 = D.form.boundaryContactDegree :=
  D.contactCompatible

/-- The packaged exterior data supplies the numerical absorption relation
`n - 1 = 1`. -/
theorem boundaryContactDegree_eq_one :
    D.form.complexDimension - 1 = 1 :=
  D.contactCompatible.trans D.rankOneExteriorNilpotent

/-- The packaged exterior data uses the absorber's own exterior rank, and that
rank is one. -/
theorem absorber_exteriorRank_eq_one :
    D.form.absorber.exteriorRank = 1 :=
  D.rankOneExterior.absorber_exteriorRank_eq_one

/-- The packaged exterior absorption data supplies the abstract output consumed
by the arithmetic dimension-forcing theorem. -/
def toSingleChannelExteriorAbsorption : SingleChannelExteriorAbsorption where
  complexDimension := D.form.complexDimension
  boundaryContactDegree_eq_one := D.boundaryContactDegree_eq_one

/-- The single-channel absorption package keeps the exterior form's complex
dimension. -/
theorem toSingleChannelExteriorAbsorption_complexDimension :
    D.toSingleChannelExteriorAbsorption.complexDimension = D.form.complexDimension :=
  rfl

/-- The single-channel absorption package keeps the exterior form's numerical
absorption relation. -/
theorem toSingleChannelExteriorAbsorption_boundaryContactDegree_eq_one :
    D.toSingleChannelExteriorAbsorption.complexDimension - 1 = 1 :=
  D.toSingleChannelExteriorAbsorption.boundaryContactDegree_eq_one

/-- Packaged exterior absorption data already forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  dimension_forcing D.toSingleChannelExteriorAbsorption

end ExteriorAbsorptionData

/-- Data-carrying Section 8.6 package.

The theorem-level output only needs the exterior absorption data to force
`n - 1 = 1`, but the paper route also carries the selected reproduction
channel and the realized hyperbolic Bergman class.  This package keeps those
concrete witnesses available alongside the exterior absorption data. -/
structure SingleChannelExteriorAbsorptionData (P : ReproductionProblem) where
  exteriorAbsorption : ExteriorAbsorptionData P
  selection : ChannelSelection P
  hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P

namespace SingleChannelExteriorAbsorptionData

variable {P : ReproductionProblem} (D : SingleChannelExteriorAbsorptionData.{u, v} P)

/-- The retained Section 8 exterior absorption form. -/
def form : SectionAbsorptionForm P :=
  D.exteriorAbsorption.form

/-- The concrete selected reproduction channel. -/
def selectedChannel : ReproductionChannel P :=
  (SingleChannelExteriorAbsorptionData.selection D).channel

/-- The selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact :
    P.Closure D.selectedChannel.normalizedKernel = P.Kernel :=
  (SingleChannelExteriorAbsorptionData.selection D).selectedChannel_exact

/-- Every reproduction channel agrees with the retained selected channel. -/
theorem allChannels_eq_selected (channel : ReproductionChannel P) :
    channel = D.selectedChannel :=
  (SingleChannelExteriorAbsorptionData.selection D).allChannels_eq_selected channel

/-- The retained exterior absorption form uses the retained selected channel. -/
theorem form_channel_eq_selectedChannel :
    D.form.channel = D.selectedChannel :=
  D.allChannels_eq_selected D.form.channel

/-- The retained exterior absorber uses the retained selected channel. -/
theorem form_absorberChannel_eq_selectedChannel :
    D.form.absorber.channel = D.selectedChannel :=
  D.form.absorberChannel_eq_channel.trans D.form_channel_eq_selectedChannel

/-- The retained exterior absorption form records the absorber's boundary
contact degree. -/
theorem form_boundaryContactDegree_eq_absorberDegree :
    D.form.boundaryContactDegree = D.form.absorber.boundaryContactDegree :=
  D.form.boundaryContactDegree_eq_absorberDegree

/-- The retained exterior absorption data supplies rank-one exterior
nilpotence. -/
theorem rankOneExteriorNilpotent :
    D.form.RankOneExteriorNilpotent :=
  D.exteriorAbsorption.rankOneExteriorNilpotent

/-- The retained exterior absorption data identifies the form's boundary
contact degree as one. -/
theorem formBoundaryContactDegree_eq_one :
    D.form.boundaryContactDegree = 1 :=
  D.exteriorAbsorption.formBoundaryContactDegree_eq_one

/-- The retained exterior absorption data identifies the absorber's boundary
contact degree as one. -/
theorem absorberBoundaryContactDegree_eq_one :
    D.form.absorber.boundaryContactDegree = 1 :=
  D.exteriorAbsorption.absorberBoundaryContactDegree_eq_one

/-- The retained exterior absorption data identifies the absorber's exterior
rank as one. -/
theorem absorber_exteriorRank_eq_one :
    D.form.absorber.exteriorRank = 1 :=
  D.exteriorAbsorption.absorber_exteriorRank_eq_one

/-- The retained exterior absorption data supplies the contact-degree
compatibility relation. -/
theorem contactCompatible_holds :
    D.form.complexDimension - 1 = D.form.boundaryContactDegree :=
  D.exteriorAbsorption.contactCompatible_holds

/-- The retained channel selection supplies the proposition-level single
normalization package. -/
theorem toSingleNormalizationChannel
    (D : SingleChannelExteriorAbsorptionData.{u, v} P) :
    SingleNormalizationChannel P :=
  ⟨SingleChannelExteriorAbsorptionData.selection D⟩

/-- The retained hyperbolic Bergman data supplies the proposition-level class. -/
theorem toHyperbolicBergmanClass
    (D : SingleChannelExteriorAbsorptionData.{u, v} P) :
    HyperbolicBergmanClass.{u, v} P :=
  HyperbolicBergmanClassData.toHyperbolicBergmanClass
    (SingleChannelExteriorAbsorptionData.hyperbolicBergman D)

/-- The retained hyperbolic Bergman data exposes the selected boundary
power-law kernel equality. -/
theorem boundaryKernel_eq_powerLaw :
    P.Kernel =
      (SingleChannelExteriorAbsorptionData.hyperbolicBergman D).boundaryPowerLawModel.powerLaw.modelKernel :=
  (SingleChannelExteriorAbsorptionData.hyperbolicBergman D).boundaryKernel_eq_powerLaw

/-- Project the Section 8.6 package to the arithmetic absorption output. -/
def toSingleChannelExteriorAbsorption : SingleChannelExteriorAbsorption :=
  D.exteriorAbsorption.toSingleChannelExteriorAbsorption

/-- The projected absorption output keeps the retained form's complex
dimension. -/
theorem toSingleChannelExteriorAbsorption_complexDimension :
    D.toSingleChannelExteriorAbsorption.complexDimension =
      D.form.complexDimension :=
  rfl

/-- The retained exterior absorption data supplies the numerical absorption
relation. -/
theorem boundaryContactDegree_eq_one :
    D.form.complexDimension - 1 = 1 :=
  D.exteriorAbsorption.boundaryContactDegree_eq_one

/-- The retained data already forces complex dimension two. -/
theorem complexDimension_eq_two :
    D.form.complexDimension = 2 :=
  D.exteriorAbsorption.complexDimension_eq_two

end SingleChannelExteriorAbsorptionData

/-- Build the data-carrying Section 8.6 package from concrete channel
selection, exterior absorption, and hyperbolic Bergman data. -/
def single_channel_exterior_absorption_data {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (selection : ChannelSelection P)
    (hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P) :
    SingleChannelExteriorAbsorptionData.{u, v} P where
  exteriorAbsorption := D
  selection := selection
  hyperbolicBergman := hyperbolicBergman

@[simp]
theorem single_channel_exterior_absorption_data_exteriorAbsorption
    {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (selection : ChannelSelection P)
    (hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P) :
    (single_channel_exterior_absorption_data D selection
      hyperbolicBergman).exteriorAbsorption = D :=
  rfl

@[simp]
theorem single_channel_exterior_absorption_data_selection
    {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (selection : ChannelSelection P)
    (hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P) :
    (single_channel_exterior_absorption_data D selection
      hyperbolicBergman).selection = selection :=
  rfl

@[simp]
theorem single_channel_exterior_absorption_data_hyperbolicBergman
    {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (selection : ChannelSelection P)
    (hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P) :
    (single_channel_exterior_absorption_data D selection
      hyperbolicBergman).hyperbolicBergman = hyperbolicBergman :=
  rfl

/-- The data-carrying Section 8.6 package gives the single-channel exterior
absorption output. -/
def single_channel_exterior_absorption_from_selection_data
    {P : ReproductionProblem}
    (D : SingleChannelExteriorAbsorptionData.{u, v} P) :
    SingleChannelExteriorAbsorption :=
  D.toSingleChannelExteriorAbsorption

/-- Data-carrying Section 8.6 route from concrete channel selection and
hyperbolic Bergman data. -/
def single_channel_exterior_absorption_from_selection
    {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (selection : ChannelSelection P)
    (hyperbolicBergman : HyperbolicBergmanClassData.{u, v} P) :
    SingleChannelExteriorAbsorption :=
  (single_channel_exterior_absorption_data D selection
    hyperbolicBergman).toSingleChannelExteriorAbsorption

/-- A compatibility theorem interface bundling the analytic/geometric inputs for
Theorem 8.6.

The data-first interface is `ExteriorAbsorptionData`; this wrapper keeps the
older theorem shape while exposing the same selected-channel, contact, rank-one,
and dimension-forcing accessors. -/
structure ExteriorAbsorptionHypotheses (P : ReproductionProblem)
    (A : SectionAbsorptionForm P) where
  singleChannel : SingleNormalizationChannel P
  hyperbolicBergman : HyperbolicBergmanClass.{u, v} P
  contactCompatible : A.BoundaryContactCompatible
  rankOneExterior : RankOneExteriorData A

namespace ExteriorAbsorptionHypotheses

variable {P : ReproductionProblem} {A : SectionAbsorptionForm P}

/-- Repackage the compatibility Section 8.6 hypotheses as theorem-ready exterior
absorption data. -/
def toExteriorAbsorptionData
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    ExteriorAbsorptionData P where
  form := A
  contactCompatible := h.contactCompatible
  rankOneExterior := h.rankOneExterior

/-- The compatibility interface uses the same section absorption form. -/
theorem toExteriorAbsorptionData_form
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    h.toExteriorAbsorptionData.form = A :=
  rfl

/-- The compatibility interface carries the contact-degree compatibility
relation. -/
theorem contactCompatible_holds
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    A.complexDimension - 1 = A.boundaryContactDegree :=
  h.contactCompatible

/-- The compatibility interface supplies rank-one exterior nilpotence. -/
theorem rankOneExteriorNilpotent
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    A.RankOneExteriorNilpotent :=
  rank_one_exterior_nilpotence h.rankOneExterior

/-- The compatibility interface identifies the boundary contact degree as one. -/
theorem boundaryContactDegree_eq_one
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    A.complexDimension - 1 = 1 :=
  h.contactCompatible.trans h.rankOneExteriorNilpotent

/-- The compatibility interface keeps the selected single normalization
channel. -/
noncomputable def selectedChannel
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) : ReproductionChannel P :=
  h.singleChannel.selectedChannel

/-- Every channel agrees with the selected channel stored in the compatibility
interface. -/
theorem allChannels_eq_selected
    (h : ExteriorAbsorptionHypotheses.{u, v} P A)
    (channel : ReproductionChannel P) :
    channel = h.selectedChannel :=
  h.singleChannel.allChannels_eq_selected channel

/-- The selected channel closes exactly back to the problem kernel. -/
theorem selectedChannel_exact
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    P.Closure h.selectedChannel.normalizedKernel = P.Kernel :=
  h.singleChannel.selectedChannel_exact

/-- The compatibility interface projects to the same single-channel exterior
absorption package as the data-first theorem. -/
def toSingleChannelExteriorAbsorption
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    SingleChannelExteriorAbsorption :=
  h.toExteriorAbsorptionData.toSingleChannelExteriorAbsorption

/-- The projected single-channel absorption package keeps the section form's
complex dimension. -/
theorem toSingleChannelExteriorAbsorption_complexDimension
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    h.toSingleChannelExteriorAbsorption.complexDimension = A.complexDimension :=
  rfl

/-- The projected single-channel absorption package keeps the numerical
absorption relation. -/
theorem toSingleChannelExteriorAbsorption_boundaryContactDegree_eq_one
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    h.toSingleChannelExteriorAbsorption.complexDimension - 1 = 1 :=
  h.boundaryContactDegree_eq_one

/-- The compatibility interface also forces complex dimension two. -/
theorem complexDimension_eq_two
    (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    A.complexDimension = 2 :=
  dimension_forcing h.toSingleChannelExteriorAbsorption

end ExteriorAbsorptionHypotheses

/-- Theorem 8.6 through the compatibility hypothesis interface.

The contact-degree compatibility and rank-one exterior data are first packaged
as `ExteriorAbsorptionData`; the theorem then projects the standard
single-channel absorption output consumed by `dimension_forcing`.
-/
def single_channel_exterior_absorption {P : ReproductionProblem}
    (A : SectionAbsorptionForm P) (h : ExteriorAbsorptionHypotheses.{u, v} P A) :
    SingleChannelExteriorAbsorption :=
  h.toSingleChannelExteriorAbsorption

/-- Theorem 8.6, using the packaged Section 8 exterior absorption data. -/
def single_channel_exterior_absorption_from_data {P : ReproductionProblem}
    (D : ExteriorAbsorptionData P)
    (_singleChannel : SingleNormalizationChannel P)
    (_hyperbolicBergman : HyperbolicBergmanClass.{u, v} P) :
    SingleChannelExteriorAbsorption :=
  D.toSingleChannelExteriorAbsorption

end NoFreeParameters
end Drk
