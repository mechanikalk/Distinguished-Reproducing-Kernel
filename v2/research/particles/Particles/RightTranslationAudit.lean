import Particles.ModePhaseCopies

/-! Counterexamples to inferring independent representation copies merely from
commuting right translations. The examples are functions of actual full modes.
The stabilizer calculation concerns the retained full-mode data, not an
unconstructed quotient by a line or chart. -/
noncomputable section
set_option autoImplicit false
namespace Particles.RightTranslationAudit
open Particles.UnitaryTools Particles.ModePhaseGeometry Particles.ModePhaseCopies
open Particles.ModeMatrixCoefficients Particles.ModeReconstruction

variable (Index : Type*)

/-- A scalar observable that reads only the state already retained by a mode. -/
def stateFunction (f : Drk.FPL.GlobalReturnSuccessor.State true Index → ℂ) : Functions Index :=
  fun m => f m.val.state

/-- Right translations retain all state-only observables pointwise. -/
theorem translate_stateFunction (U : SU CarrierIndex)
    (f : Drk.FPL.GlobalReturnSuccessor.State true Index → ℂ) :
    translate Index U (stateFunction Index f) = stateFunction Index f := by
  funext m
  change f (right Index U m).val.state = f m.val.state
  rw [right_state]

def constantOne : Functions Index := fun _ => 1

theorem constantOne_nonzero : constantOne Index ≠ 0 := by
  intro h
  have he := congrFun h (identityMode Index)
  exact one_ne_zero he

@[simp] theorem translate_constantOne (U : SU CarrierIndex) :
    translate Index U (constantOne Index) = constantOne Index := rfl

@[simp] theorem action_constantOne (p : DeterminantComparison.Group) :
    functionAction Index p (constantOne Index) = constantOne Index := rfl

def constantLine : Submodule ℂ (Functions Index) := Submodule.span ℂ {constantOne Index}

theorem constantLine_nonzero : constantLine Index ≠ ⊥ := by
  intro h
  have hc : constantOne Index ∈ constantLine Index := Submodule.subset_span (Set.mem_singleton _)
  rw [h, Submodule.mem_bot] at hc
  exact constantOne_nonzero Index hc

/-- The nonzero comparison-invariant constant subrepresentation is fixed pointwise. -/
theorem translate_constantLine (U : SU CarrierIndex) (f : constantLine Index) :
    translate Index U f.val = f.val := by
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp f.property
  rw [← hz, map_smul, translate_constantOne]

theorem action_constantLine (p : DeterminantComparison.Group) (f : constantLine Index) :
    functionAction Index p f.val = f.val := by
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp f.property
  rw [← hz, map_smul, action_constantOne]

/-- Any three right translates of this existing observable are identical. -/
def combineConstants (U : Fin 3 → SU CarrierIndex) : (Fin 3 → ℂ) →ₗ[ℂ] Functions Index where
  toFun z := ∑ k, z k • translate Index (U k) (constantOne Index)
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z w := by
    change (∑ k, (z * w k) • translate Index (U k) (constantOne Index)) =
      z • ∑ k, w k • translate Index (U k) (constantOne Index)
    rw [Finset.smul_sum]
    simp only [smul_smul]

def kernelWitness : Fin 3 → ℂ := ![1,-1,0]

theorem kernelWitness_nonzero : kernelWitness ≠ 0 := by
  intro h
  have he := congrFun h 0
  exact one_ne_zero he

theorem combineConstants_kernel (U : Fin 3 → SU CarrierIndex) :
    combineConstants Index U kernelWitness = 0 := by
  simp [combineConstants, kernelWitness, Fin.sum_univ_three]

/-- Equivariance of the individual translate maps does not imply independence. -/
theorem combineConstants_not_injective (U : Fin 3 → SU CarrierIndex) :
    ¬ Function.Injective (combineConstants Index U) := by
  intro h
  exact kernelWitness_nonzero (h ((combineConstants_kernel Index U).trans (map_zero _).symm))

/-- The existing right action has trivial stabilizers on retained full modes. -/
theorem right_fixes_iff (U : SU CarrierIndex) (m : ModeOrbit.Orbit Index) :
    right Index U m = m ↔ U = 1 := by
  constructor
  · intro h
    have hH := congrArg (fun n : ModeOrbit.Orbit Index => n.val.fullFrame) h
    change (right Index U m).val.fullFrame = m.val.fullFrame at hH
    rw [right_fullFrame] at hH
    apply Subtype.ext
    exact mul_left_cancel (hH.trans (mul_one m.val.fullFrame).symm)
  · rintro rfl
    exact right_one Index m

private theorem normalized_state_injective (m n : Mode true Index)
    (h : m.val.state = n.val.state) : m = n := by
  have hs : toState true Index m = toState true Index n := Subtype.ext h
  have hm := congrArg (fromState true Index) hs
  simpa only [fromState_toState] using hm

/-- Preserving the normalized image while retaining its state forces the right
translation to be the identity. A U(2) stabilizer is not a property of this action. -/
theorem right_normalized_iff (U : SU CarrierIndex) (m : Mode true Index) :
    (∃ n : Mode true Index,
      right Index U (ModeOrbit.includeNormalized Index m) = ModeOrbit.includeNormalized Index n) ↔
      U = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    have hs := congrArg (fun x : ModeOrbit.Orbit Index => x.val.state) hn
    change (right Index U (ModeOrbit.includeNormalized Index m)).val.state =
      (ModeOrbit.includeNormalized Index n).val.state at hs
    rw [right_state, ModeOrbit.includeNormalized_data, ModeOrbit.includeNormalized_data] at hs
    have hmn : m = n := normalized_state_injective Index m n hs
    rw [← hmn] at hn
    exact (right_fixes_iff Index U _).mp hn
  · rintro rfl
    exact ⟨m, right_one Index _⟩

end Particles.RightTranslationAudit
