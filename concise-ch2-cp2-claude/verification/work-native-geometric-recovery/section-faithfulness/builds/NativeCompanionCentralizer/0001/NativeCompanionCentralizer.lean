import NativeCompanionNormalForm

/-! The coordinate scalar subalgebra is selected inside the generated algebra
by commutation with all pairs of unit companions. No named coordinate,
preferred imaginary phase or prescribed scalar action occurs in the test. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeCompanionNormalForm
open NativeCompletedPointGeometry
open NativeCompletedCompanionScalars
open NativeCauchyScalars (star imag)

/-- Companion pairs are complex-linear rotations. -/
def CommutesWithPairs (f : Point → Point) : Prop :=
  ∀ d e, PhaseUnit d → PhaseUnit e → ∀ x,
    f (phaseCompanion d (phaseCompanion e x)) = phaseCompanion d (phaseCompanion e (f x))

theorem scalar_commutes (a : Scalar) : CommutesWithPairs (scalarAction a) := by
  intro d e _ _ x
  rw [companion_composition,companion_composition,← scalarAction_mul,← scalarAction_mul,
    show a * -(d*star e) = -(d*star e)*a by grind]

theorem normal_commutes_iff (a b : Scalar) : CommutesWithPairs (normal a b) ↔ b=0 := by
  constructor
  · intro h
    have h' := h imag 1 NativeCompletedPhaseCoverage.imag_unit one_phase_unit firstAxis
    rw [companion_composition,companion_composition,star_one,normal_first] at h'
    have hs := congrArg Prod.snd h'
    simp only [normal,scalarAction,firstAxis,star_mul,star_one,star_neg,
      show star imag = -imag from NativeCompletedPhaseCoverage.imag_skew] at hs
    have hi := NativeCompletedPhaseCoverage.imag_square
    have ht := NativeCauchyScalars.half_doubles
    grind
  · intro hb
    rw [hb,normal_scalar]
    exact scalar_commutes a

theorem scalar_iff (f : Point → Point) :
    (Generated f ∧ CommutesWithPairs f) ↔ ∃ a, f=scalarAction a := by
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨a,b,rfl⟩ := (generated_iff f).mp hf
    rw [(normal_commutes_iff a b).mp h,normal_scalar]
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨every_scalar_generated a,scalar_commutes a⟩

theorem scalar_unique (f : Point → Point) (hf : Generated f) (h : CommutesWithPairs f) :
    ∃ a, f=scalarAction a ∧ ∀ b, f=scalarAction b → b=a := by
  obtain ⟨a,ha⟩ := (scalar_iff f).mp ⟨hf,h⟩
  exact ⟨a,ha,fun b hb => scalarAction_faithful b a
    (fun x => congrFun (hb.symm.trans ha) x)⟩

theorem norm_action (a b : Scalar) (x : Point) :
    pointNorm (normal a b x) = norm a b * pointNorm x := by
  simp only [pointNorm,pairing,normal,norm,star_add,star_mul,star_neg,star_involutive]
  grind

/-- A nonzero generated map preserves the non-null locus. -/
theorem kernel_trivial (f : Point → Point) (hf : Generated f) (hn : f ≠ (fun _ => origin))
    (x : Point) (h : f x=origin) : x=origin := by
  obtain ⟨a,b,rfl⟩ := (generated_iff f).mp hf
  have h₀ : norm a b ≠ 0 := fun hz => hn ((normal_zero_iff a b).mpr hz)
  have h₁ := NativeCompletedPhaseCoverage.cancel _ h₀
  have h₂ := norm_action a b x
  rw [h] at h₂
  have h₃ : pointNorm origin=0 := by simp only [origin,pointNorm,pairing,star_zero]; grind
  rw [h₃] at h₂
  apply NativeCompletedDatumBridge.point_anisotropy
  grind

end Concise.NativeCompanionNormalForm
