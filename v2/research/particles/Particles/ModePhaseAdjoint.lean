import Particles.ModePhaseCopies
import Particles.AdjointCarrier
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Identify the constructed common coefficient carrier using its exact orbit
span. Its dimension is derived from the traceless carrier, not postulated. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModePhaseAdjoint
open Particles.UnitaryTools Particles.ModeMatrixCoefficients Particles.ModePhaseCopies
open Particles.ModePhaseGeometry

private theorem seed_eq : ModePhaseMatrices.X0 =
    AdjointCarrier.conjugation ModePhaseMatrices.eigenbasis.val
      (AdjointCarrier.unit AdjointCarrier.a AdjointCarrier.b) := by
  unfold ModePhaseMatrices.X0
  rw [ModePhaseMatrices.reindex_unitSeed]
  rfl

theorem seed_orbit_span : AdjointCarrier.orbitSpan ModePhaseMatrices.X0 = AdjointCarrier.traceless := by
  rw [seed_eq]
  exact AdjointCarrier.orbitSpan_conjugated_unit_eq_traceless _

theorem seed_traceless : ModePhaseMatrices.X0 ∈ AdjointCarrier.traceless := by
  rw [← seed_orbit_span]
  exact AdjointCarrier.self_mem_orbitSpan _

variable (Index : Type*)

theorem observable_traceless (m : ModeOrbit.Orbit Index) :
    observable Index ModePhaseMatrices.X0 m ∈ AdjointCarrier.traceless := by
  change (AdjointCarrier.conjugation m.val.fullFrame ModePhaseMatrices.X0).trace = 0
  rw [AdjointCarrier.trace_conjugation]
  exact seed_traceless

/-- Every linear functional on the calculated traceless carrier gives an actual mode function. -/
def fromDual : Module.Dual ℂ AdjointCarrier.traceless →ₗ[ℂ] Common Index where
  toFun L := ⟨coefficients Index ModePhaseMatrices.X0 (L.comp AdjointCarrier.projection), ⟨_, rfl⟩⟩
  map_add' L M := by apply Subtype.ext; funext m; rfl
  map_smul' z L := by apply Subtype.ext; funext m; rfl

/-- Testing all actual placed modes detects every functional on the orbit span. -/
theorem fromDual_injective : Function.Injective (fromDual Index) := by
  intro L M h
  have hf := congrArg Subtype.val h
  have hker : AdjointCarrier.orbitSpan ModePhaseMatrices.X0 ≤
      LinearMap.ker ((L - M).comp AdjointCarrier.projection) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U, rfl⟩
    have he := congrFun hf (right Index U (identityMode Index))
    change L (AdjointCarrier.projection (observable Index ModePhaseMatrices.X0 _)) =
      M (AdjointCarrier.projection (observable Index ModePhaseMatrices.X0 _)) at he
    rw [observable, right_fullFrame, identityMode_fullFrame, one_mul] at he
    change L (AdjointCarrier.projection (AdjointCarrier.conjugation U.val ModePhaseMatrices.X0)) =
      M (AdjointCarrier.projection (AdjointCarrier.conjugation U.val ModePhaseMatrices.X0)) at he
    exact sub_eq_zero.mpr he
  rw [seed_orbit_span] at hker
  apply LinearMap.ext
  intro X
  have hx := hker X.property
  change (L - M) (AdjointCarrier.projection X.val) = 0 at hx
  rw [AdjointCarrier.projection_subtype] at hx
  exact sub_eq_zero.mp hx

theorem fromDual_surjective : Function.Surjective (fromDual Index) := by
  intro f
  obtain ⟨L, hL⟩ := f.property
  refine ⟨L.comp AdjointCarrier.traceless.subtype, ?_⟩
  apply Subtype.ext
  rw [← hL]
  funext m
  change L (AdjointCarrier.projection (observable Index ModePhaseMatrices.X0 m)).val =
    L (observable Index ModePhaseMatrices.X0 m)
  have h := AdjointCarrier.projection_subtype
    (⟨observable Index ModePhaseMatrices.X0 m, observable_traceless Index m⟩ : AdjointCarrier.traceless)
  exact congrArg (fun X : AdjointCarrier.traceless => L X.val) h

/-- A derived eight-dimensional coefficient carrier, with no quotient hypothesis. -/
def dualEquiv : Module.Dual ℂ AdjointCarrier.traceless ≃ₗ[ℂ] Common Index :=
  LinearEquiv.ofBijective (fromDual Index) ⟨fromDual_injective Index, fromDual_surjective Index⟩

theorem common_dimension : Module.finrank ℂ (Common Index) = 8 := by
  rw [← (dualEquiv Index).finrank_eq, Subspace.dual_finrank_eq]
  exact AdjointCarrier.traceless_dimension

theorem phase_component_dimension (k : Fin 3) :
    Module.finrank ℂ (PhaseComponent Index k) = 8 := by
  rw [← (copyEquiv Index k).finrank_eq]
  exact common_dimension Index

end Particles.ModePhaseAdjoint
