import Particles.ModeActionDescent
import HilbertPolya.CompactReturnSpectrum

/-! The linear content already retained by every compact mode.
`Matter` is a name for that existing carrier, not a physical particle-selection
axiom. The comparison action on content is derived from `ModeOrbit.act_data`.
It factors through the frame; carrier placements are not extra matter entries. -/
noncomputable section
set_option autoImplicit false
namespace Particles.MatterRepresentation
open Particles.UnitaryTools Drk.FPL
open GlobalReturnSuccessor

abbrev Matter := sectionSpan true

/-- The existing section transport, bundled as a linear equivalence. -/
def transport (B : U FrameIndex) : Matter ≃ₗ[ℂ] Matter where
  toFun := sectionTransport true B.val
  invFun := sectionTransport true B.val.conjTranspose
  left_inv f := by
    apply Subtype.ext
    funext z
    change (f : Section) (B.val.conjTranspose.mulVec (B.val.conjTranspose.conjTranspose.mulVec z)) = _
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, show B.val.conjTranspose * B.val = 1 from B.property.1, Matrix.one_mulVec]
  right_inv f := sectionTransport_inverse true B.val B.property.1 f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem transport_apply (B : U FrameIndex) (f : Matter) (z : Vec) :
    (transport B f : Section) z = (f : Section) (B.val.conjTranspose.mulVec z) := rfl

def frameRepresentation : U FrameIndex →* (Matter ≃ₗ[ℂ] Matter) where
  toFun := transport
  map_one' := by
    ext f z
    change (f : Section) ((1 : Matrix FrameIndex FrameIndex ℂ).conjTranspose.mulVec z) = _
    simp
  map_mul' B C := by
    ext f z
    change (f : Section) ((B.val * C.val).conjTranspose.mulVec z) =
      (f : Section) (C.val.conjTranspose.mulVec (B.val.conjTranspose.mulVec z))
    rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]

/-- Equality-convention comparison action on the existing linear content. -/
def comparisonRepresentation : DeterminantComparison.Group →* (Matter ≃ₗ[ℂ] Matter) :=
  frameRepresentation.comp ((MonoidHom.snd _ _).comp DeterminantComparison.character.ker.subtype)

/-- The coefficient carrier is identified with the actual retained section span. -/
def coordinates : (Fin 10 → ℂ) ≃ₗ[ℂ] Matter :=
  CompactCubicSections.coordinateEquiv.trans
    (LinearEquiv.ofEq _ _ CompactCubicSections.kernel_sections_span_eq.symm)

@[simp] theorem coordinates_apply (c : Fin 10 → ℂ) (z : Vec) :
    (coordinates c : Section) z = CompactCubicSections.synthesis c z := rfl

theorem matter_finrank : Module.finrank ℂ Matter = 10 := by
  rw [← coordinates.finrank_eq]
  simp

/-- Every content slot is retained; no number of slots is selected. -/
abbrev Contents (Index : Type*) := Index → Matter

def contents (Index : Type*) (m : ModeOrbit.Orbit Index) : Contents Index :=
  m.val.state.content

theorem contents_equivariant (Index : Type*) (p : DeterminantComparison.Group)
    (m : ModeOrbit.Orbit Index) (i : Index) :
    contents Index (ModeOrbit.act Index p m) i =
      comparisonRepresentation p (contents Index m i) := by
  rw [contents, ModeOrbit.act_data]
  rfl

/-- Every possible indexed section content is realized by an existing mode. -/
theorem contents_surjective (Index : Type*) : Function.Surjective (contents Index) := by
  intro c
  let s : AdmittedAction.AdmittedState true Index :=
    ⟨{(ModeReconstruction.seedState true Index).val with content := c},
      (ModeReconstruction.seedState true Index).property⟩
  exact ⟨ModeOrbit.includeNormalized Index (ModeReconstruction.fromState true Index s), rfl⟩

/-- Pure determinant-one carrier placement acts trivially on this content. -/
theorem carrier_only_trivial (p : DeterminantComparison.Group) (h : p.val.2 = 1)
    (f : Matter) : comparisonRepresentation p f = f := by
  change frameRepresentation p.val.2 f = f
  rw [h, map_one]
  rfl

/-- The lifted action is on the same effective quotient, with no new charge law. -/
def coveringRepresentation : RankPairQuotient.Cover →* (Matter ≃ₗ[ℂ] Matter) :=
  comparisonRepresentation.comp RankPairQuotient.cover

theorem covering_kernel_trivial (x : RankPairQuotient.Cover)
    (hx : x ∈ RankPairQuotient.cover.ker) : coveringRepresentation x = 1 := by
  change comparisonRepresentation (RankPairQuotient.cover x) = 1
  rw [show RankPairQuotient.cover x = 1 from hx, map_one]

end Particles.MatterRepresentation
