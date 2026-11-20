import Drk.Papers.Logicality.AdmissionReflection
import Drk.Papers.Logicality.Presentation

/-!
Whole-witness evaluation using the complete current datum and its internal
kernel. Every indexed section is retained. A certificate, asserted truth-status
or syntactic construction is NOT introduced as a new admission criterion.
These are exact reproductive prerequisites for the internal-authority/Godel
bridge, not an encoding of arithmetic or a proof of witness nonadmission.
-/

noncomputable section
namespace Drk.Logicality.Datum

open Drk.FPL.GeneratedSectionPresentations Drk.FPL.ReproductiveSpecificationSymmetry

/-- The existing finite evaluator reads the kernel from this same whole state.
Its approximation index is constant, not a new state field or history counter. -/
def evaluateWitness (D : Datum) (s : D.State) (p : Presentation s) : Basis × D.State :=
  D.construction.evaluate s.kernelIn s p 0

/-- No evaluator or action is supplied by the witness author. -/
theorem evaluateWitness_eq_generated (D : Datum) (s : D.State) (p : Presentation s) :
    D.evaluateWitness s p = value s p := by
  cases s
  rfl

/-- Identifies both returned kernel and whole successor, including all content. -/
theorem evaluateWitness_eq_actual (D : Datum) (s : D.State) (p : Presentation s) :
    D.evaluateWitness s p =
      (Drk.FPL.IntrinsicPhaseSuccessor.gluedKernel D.compact D.Index s, D.successor s) := by
  rw [D.evaluateWitness_eq_generated]
  exact value_eq_actual_output s p

/-- Different expansions cannot change the whole witness or its basis. -/
theorem evaluateWitness_independent (D : Datum) (s : D.State) (p q : Presentation s) :
    D.evaluateWitness s p = D.evaluateWitness s q := by
  rw [D.evaluateWitness_eq_actual, D.evaluateWitness_eq_actual]

/-- This computed output exists on candidates too; definedness alone is not
reproductive admission. No assumption of input admission occurs in this iff. -/
theorem evaluateWitness_admissible_iff (D : Datum) (s : D.State) (p : Presentation s) :
    D.Admissible (D.evaluateWitness s p).2 ↔ D.Admissible s := by
  rw [D.evaluateWitness_eq_actual]
  exact D.successor_admissible_iff s

/-- The computed full output satisfies every specification clause exactly when
the input is admitted. It is never licensed by a separately attached status. -/
theorem evaluateWitness_specification_iff (D : Datum) (s : D.State) (p : Presentation s) :
    D.Output s (D.evaluateWitness s p) ↔ D.Admissible s := by
  constructor
  · intro h
    exact ⟨_, h⟩
  · intro hs
    rw [D.evaluateWitness_eq_generated]
    exact presentation_satisfies_specification ((D.admissible_iff s).mp hs) p

/-- The full output relation is equivalent to same-input evaluation with admitted
produced state. Input admission is recovered, not supplied as a new premise. -/
-- Review role: MAIN | Logicality.Datum.output_iff_admitted_evaluation
theorem output_iff_admitted_evaluation (D : Datum) (s : D.State)
    (y : Basis × D.State) (p : Presentation s) :
    D.Output s y ↔ D.evaluateWitness s p = y ∧ D.Admissible y.2 := by
  constructor
  · intro h
    have hs : D.Admissible s := ⟨_, h⟩
    exact ⟨D.output_unique ((D.evaluateWitness_specification_iff s p).mpr hs) h,
      D.output_admissible h⟩
  · rintro ⟨he, ht⟩
    have hs := (D.evaluateWitness_admissible_iff s p).mp (he.symm ▸ ht)
    exact he ▸ (D.evaluateWitness_specification_iff s p).mpr hs

/-- The internally carried kernel and actual returned kernel agree whenever the
produced whole witness is admitted. The source admission follows by reflection. -/
theorem admitted_evaluation_internal_basis (D : Datum) (s : D.State) (p : Presentation s)
    (ht : D.Admissible (D.evaluateWitness s p).2) :
    (D.evaluateWitness s p).1 = s.kernelIn ∧
      (D.evaluateWitness s p).2.kernelIn = s.kernelIn := by
  have hs := (D.evaluateWitness_admissible_iff s p).mp ht
  have hout := (D.evaluateWitness_specification_iff s p).mpr hs
  exact ⟨(D.output_basis hout).trans (D.admitted_internal_basis hs).symm,
    (D.admitted_internal_basis ht).trans (D.admitted_internal_basis hs).symm⟩

/-- A genuinely distinct returned basis is incompatible with the full output
specification. This does not assert that semantic strengthening changes K;
that identification is a separate, as-yet-unconstructed interpretation. -/
theorem distinct_basis_excludes_output (D : Datum) (s t : D.State) (K : Basis)
    (hK : K ≠ D.basis) : ¬ D.Output s (K, t) :=
  fun h => hK (D.output_basis h)

/-- A whole-state history is exactly the actual evaluated history starting with
admission. All subsequent admissions are derived, including all section fields. -/
-- Review role: MAIN | Logicality.Datum.history_iff_evaluations
theorem history_iff_evaluations (D : Datum) (history : ℕ → D.State)
    (returned : ℕ → Basis) :
    D.IsHistory history returned ↔ D.Admissible (history 0) ∧
      ∀ n (p : Presentation (history n)),
        D.evaluateWitness (history n) p = (returned n, history (n + 1)) := by
  constructor
  · intro h
    refine ⟨⟨_, h 0⟩, ?_⟩
    intro n p
    exact ((D.output_iff_admitted_evaluation _ _ p).mp (h n)).1
  · rintro ⟨hzero, heval⟩
    have hadm : ∀ n, D.Admissible (history n) := by
      intro n
      induction n with
      | zero => exact hzero
      | succ n ih =>
        let p : Presentation (history n) := fun i =>
          Classical.choice (expansion_nonempty D.compact ((history n).content i))
        have ht := (D.evaluateWitness_admissible_iff _ p).mpr ih
        simpa only [heval n p] using ht
    intro n
    let p : Presentation (history n) := fun i =>
      Classical.choice (expansion_nonempty D.compact ((history n).content i))
    exact heval n p ▸ (D.evaluateWitness_specification_iff _ p).mpr (hadm n)

/-- Whole evaluated histories cannot silently change the internal basis or any
component of the implemented history. No stepwise admission is postulated. -/
theorem evaluated_history_identification (D : Datum)
    (history : ℕ → D.State) (returned : ℕ → Basis)
    (hzero : D.Admissible (history 0))
    (heval : ∀ n (p : Presentation (history n)),
      D.evaluateWitness (history n) p = (returned n, history (n + 1))) :
    history = (fun n => D.orbit n (history 0)) ∧ returned = fun _ => D.basis :=
  D.history_identification history returned rfl
    ((D.history_iff_evaluations history returned).mpr ⟨hzero, heval⟩)

/-- Admission is preserved and reflected by finite full-event derivations.
This is about the existing event relation, not an arbitrary formal proof system. -/
theorem derivation_admission_iff (D : Datum) {s t : D.State} (h : D.Derives s t) :
    D.Admissible t ↔ D.Admissible s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    have hm := (D.rule_endpoints hstep).1
    exact iff_of_true (D.rule_endpoints hstep).2 (ih.mp hm)

/-- The internally carried basis remains the same along every licensed path. -/
theorem derivation_internal_basis (D : Datum) {s t : D.State}
    (hs : D.Admissible s) (h : D.Derives s t) : t.kernelIn = s.kernelIn :=
  (D.admitted_internal_basis ((D.derivation_admission_iff h).mpr hs)).trans
    (D.admitted_internal_basis hs).symm

end Drk.Logicality.Datum
