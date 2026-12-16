import Drk.Papers.Logicality.History

/-! Allowed unitary coordinate changes of the complete existing construction.
Every kernel field, frame and indexed section is transported together. No
arbitrary equivalence, rescaling or independent action is declared a symmetry. -/

noncomputable section
namespace Drk.Logicality.Datum

open Drk.FPL.ActualSuccessorCovariance Drk.FPL.ReproductiveSpecificationSymmetry
variable (D : Datum)

def transport (U : Matrix (Fin 2) (Fin 2) ℂ) (s : D.State) : D.State :=
  transportState D.compact D.Index U s

/-- Symmetry is derived for every equation of the full output specification. -/
theorem output_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : D.State} {y : Basis × D.State}
    (h : D.Output s y) : D.Output (D.transport U s) (transportOutput U y) :=
  specification_transport U hU h

theorem admissible_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : D.State} (hs : D.Admissible s) :
    D.Admissible (D.transport U s) := by
  obtain ⟨y, hy⟩ := hs
  exact ⟨_, D.output_transport U hU hy⟩

theorem event_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s t : D.State} (h : D.Event s t) :
    D.Event (D.transport U s) (D.transport U t) := by
  have ht := D.output_transport U hU h
  have hk := D.output_basis ht
  have hp : transportOutput U (D.basis, t) = (D.basis, D.transport U t) :=
    Prod.ext hk rfl
  rw [hp] at ht
  exact ht

theorem successor_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : D.State} (hs : D.Admissible s) :
    D.successor (D.transport U s) = D.transport U (D.successor s) :=
  successor_covariant_of_specification U hU ((D.admissible_iff s).mp hs)

theorem orbit_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : D.State} (hs : D.Admissible s) (n : ℕ) :
    D.orbit n (D.transport U s) = D.transport U (D.orbit n s) :=
  history_covariant_of_specification U hU ((D.admissible_iff s).mp hs) n

/-- Allowed finite evaluations, including every content section, transport
by the same complete output relation. Their covariance is not assumed. -/
theorem evaluated_presentations_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : D.State} (hs : D.Admissible s)
    (p : Drk.FPL.GeneratedSectionPresentations.Presentation s)
    (q : Drk.FPL.GeneratedSectionPresentations.Presentation (D.transport U s)) :
    Drk.FPL.GeneratedSectionPresentations.value _ q =
      transportOutput U (Drk.FPL.GeneratedSectionPresentations.value s p) :=
  presentation_values_transport U hU ((D.admissible_iff s).mp hs) p q

end Drk.Logicality.Datum
