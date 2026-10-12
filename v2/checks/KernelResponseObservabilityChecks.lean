import Drk.Papers.NoFreeParameters.KernelResponseObservability

noncomputable section
open Drk.FPL.KernelResponseObservability Drk.FPL.KernelJetCarrier
open Drk.FPL.CayleyPairReturn Drk.FPL.PolynomialReturnAudit

#print axioms jet_ne_zero
#print axioms cayley_spectator_fixed
#print axioms cayley_spectator_curve_fixed
#print axioms cayley_spectator_iterate_fixed
#print axioms cayley_spectator_section_fixed
#print axioms cayley_spectator_jet_fixed
#print axioms spectator_curve_observable
#print axioms response_injective_of_jet_factorization
#print axioms response_injective_of_transported_jet_factorization
#print axioms dimension_le_two_of_response_factorization
#print axioms no_factorization_of_invisible_nonzero_direction

-- The alternative return supplies unitarity; full jet factorization is still
-- the separate response-completeness premise.
example {n : Type*} [Fintype n] [DecidableEq n] {Y : Type*}
    (p : ℕ) (hp : p ≠ 0) (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ)
    (response : (n → ℂ) → Y) (decode : Y → ((n → ℂ) → ℂ))
    (hfactor : ∀ v, Drk.FPL.KernelSectionTransport.pullback (cayleyReturn Q t)
      (jet p v) = decode (response v)) : Function.Injective response :=
  response_injective_of_transported_jet_factorization p hp _ (cayley_unitary Q P h t)
    response decode hfactor

-- The dimension endpoint uses the factorization, not reproduction alone.
example {m : ℕ} (p : ℕ) (hp : p ≠ 0)
    (response : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (decode : (Fin 2 → ℂ) → ((Fin (m + 2) → ℂ) → ℂ))
    (hfactor : ∀ v, jet p v = decode (response v)) : m + 2 = 2 := by
  have h := dimension_le_two_of_response_factorization p hp response decode hfactor
  simp only [Fintype.card_fin] at h
  omega
