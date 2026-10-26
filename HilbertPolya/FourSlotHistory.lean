import HilbertPolya.NativeCoherentMatching

/-!
The four consecutive section events can also be stored as four simultaneous
slots. Fixedness of this transported history is equivalent to consistency of
the four links, and does not impose one-event fixedness on its first section.
The final endpoint instantiates the construction with the actual admitted
reproductive section return.
-/

noncomputable section
namespace HilbertPolya.FourSlotHistory

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

abbrev History (E : Type*) := Fin 4 → E

def history (R : E →ₗ[ℂ] E) (f : E) : History E :=
  ![f, R f, R (R f), R (R (R f))]

def advance (R : E →ₗ[ℂ] E) (x : History E) : History E :=
  ![R (x 3), R (x 0), R (x 1), R (x 2)]

theorem history_injective (R : E →ₗ[ℂ] E) : Function.Injective (history R) := by
  intro f g h
  exact congrFun h 0

/-- Simultaneous history fixedness encodes the full cycle, not `R f = f`. -/
theorem history_fixed_iff (R : E →ₗ[ℂ] E) (f : E) :
    advance R (history R f) = history R f ↔ R (R (R (R f))) = f := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    ext i
    fin_cases i <;> simp [advance, history, h]

theorem fixed_history_iff (R : E →ₗ[ℂ] E) (x : History E) :
    advance R x = x ↔
      ∃ f : E, R (R (R (R f))) = f ∧ x = history R f := by
  constructor
  · intro h
    have h0 : R (x 3) = x 0 := congrFun h 0
    have h1 : R (x 0) = x 1 := congrFun h 1
    have h2 : R (x 1) = x 2 := congrFun h 2
    have h3 : R (x 2) = x 3 := congrFun h 3
    refine ⟨x 0, ?_, ?_⟩
    · rw [h1, h2, h3, h0]
    · ext i
      fin_cases i <;> simp [history, h1, h2, h3]
  · rintro ⟨f, hf, rfl⟩
    exact (history_fixed_iff R f).2 hf

theorem advance_fourth (R : E →ₗ[ℂ] E) (x : History E) :
    advance R (advance R (advance R (advance R x))) =
      fun j => R (R (R (R (x j)))) := by
  ext i
  fin_cases i <;> rfl

theorem advance_fourth_eq_self (R : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (x : History E) :
    advance R (advance R (advance R (advance R x))) = x := by
  rw [advance_fourth]
  funext i
  exact hR (x i)

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelJetCarrier
  Drk.FPL.IntrinsicPhaseSuccessor HilbertPolya.NativeReturnResolvent

/-- The fixed four-slot history is supplied by the actual reproductive
construction for every retained section, with no scalar matching premise. -/
theorem actual_history_fixed {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (f : sectionSpan compact) :
    advance (returnOperator s) (history (returnOperator s) f) =
      history (returnOperator s) f := by
  exact (history_fixed_iff (returnOperator s) f).2
    (returnOperator_fourth s hs f)

/-- An actual admitted marker supplies simultaneous history reproduction
without one-event fixedness, on either compact sign. -/
theorem exists_actual_fixed_history_nonfixed_first (compact : Bool) :
    ∃ s : State compact Unit, GluedAdmitted compact Unit s ∧
      ∃ f : sectionSpan compact,
        advance (returnOperator s) (history (returnOperator s) f) =
          history (returnOperator s) f ∧ returnOperator s f ≠ f := by
  let s := NativeCoherentMatching.seed compact
  let f := NativeCoherentMatching.marker compact 0
  have hs : GluedAdmitted compact Unit s := NativeCoherentMatching.seed_admitted compact
  refine ⟨s, hs, f, actual_history_fixed s hs f, ?_⟩
  intro h
  change returnOperator (NativeCoherentMatching.seed compact)
      (NativeCoherentMatching.marker compact 0) = NativeCoherentMatching.marker compact 0 at h
  rw [NativeCoherentMatching.marker_transport] at h
  have he := congrArg (fun g : sectionSpan compact =>
    (g : Section) (NativeCoherentMatching.markerLabel 0)) h
  have hv := NativeCoherentMatching.marker_values compact
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  change (NativeCoherentMatching.marker compact 1 : Section)
      (NativeCoherentMatching.markerLabel 0) =
    (NativeCoherentMatching.marker compact 0 : Section)
      (NativeCoherentMatching.markerLabel 0) at he
  rw [h1, h0] at he
  cases compact <;> norm_num at he

end HilbertPolya.FourSlotHistory
