import Drk.Papers.NoFreeParameters

/-! The balanced (traceless) transport: horizontal symmetry, the whole-space
quadratic return, and tracelessness force `n = 2`. The trace condition is a
named input, not a clause; see `CH2ModelChecks` for the model side. -/

noncomputable section
open Drk.FPL.BalancedTransport

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

example {Q : H →ₗ[ℂ] H} {p : H} {W : Submodule ℂ H} {a b : ℂ} (h : Split Q p W a b) :
    LinearMap.trace ℂ H Q + b = a + (Module.finrank ℂ H : ℂ) * b := h.trace_add
example {Q : H →ₗ[ℂ] H} {p : H} {W : Submodule ℂ H} {a b : ℂ} (h : Split Q p W a b)
    (hsq : a ^ 2 = b ^ 2) (hb : b ≠ 0) (htr : LinearMap.trace ℂ H Q = 0) :
    Module.finrank ℂ H = 2 := h.finrank_eq_two hsq hb htr
example {Q : H →ₗ[ℂ] H} {p : H} {W : Submodule ℂ H} {a b ω : ℂ} (h : Split Q p W a b)
    (hω : ω ≠ 0) (hsq : Q ∘ₗ Q = (-(ω ^ 2)) • LinearMap.id) (htr : LinearMap.trace ℂ H Q = 0) :
    Module.finrank ℂ H = 2 := h.finrank_eq_two_of_quadratic hω hsq htr

#print axioms Split.trace_add
#print axioms Split.finrank_eq_two
#print axioms Split.finrank_eq_two_of_quadratic
