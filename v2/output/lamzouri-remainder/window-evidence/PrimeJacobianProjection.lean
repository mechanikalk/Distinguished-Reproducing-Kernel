import PrimeJacobianCM
import PrimeOrientedTriple
import Mathlib.Tactic.Module

/-!
# Descent of a Jacobian rotation through a one-dimensional quotient

The coefficient field is the rational endomorphism algebra of the elliptic
target. Precomposition by the rotation acts on the vector space of maps to
that target. These lemmas isolate the input needed from the geometry.
-/

namespace CompactDualSpectrum

section Trace

variable {J B E : Type*} [AddCommGroup J] [AddCommGroup B] [AddCommGroup E]

/-- The norm relation for the order-three quotient kills the sum of the
three translates of every projection that vanishes on the companion. -/
theorem projection_trace (R : J →+ J) (g : J →+ B) (j : B →+ J)
    (hnorm : ∀ z, j (g z) = z + R z + R (R z))
    (q : J →+ E) (hkill : ∀ b, q (j b) = 0) (z : J) :
    q z + q (R z) + q (R (R z)) = 0 := by
  rw [← map_add, ← map_add, ← hnorm, hkill]

end Trace

namespace JacobianProjection

section Coefficients

variable {K : Type*} [Field K]

/-- A row (a,b) intertwined with a scalar c. The test is stated for all
inputs, including the case in which the row has a nontrivial kernel. -/
def Intertwines (a b c : K) : Prop :=
  ∀ x y : K, a*y + b*(-x-y) = c*(a*x + b*y)

theorem row_criterion {a b c : K} (hn : a ≠ 0 ∨ b ≠ 0) :
    Intertwines a b c ↔ b = -c*a ∧ c^2+c+1 = 0 := by
  constructor
  · intro h
    have h₁ : -b = c*a := by simpa using h 1 0
    have h₂ : a-b = c*b := by simpa [sub_eq_add_neg] using h 0 1
    have he : b = -c*a := by linear_combination -h₁
    have ha : a ≠ 0 := by
      rintro rfl
      simp [he] at hn
    refine ⟨he, (mul_eq_zero.mp (show a*(c^2+c+1) = 0 from ?_)).resolve_left ha⟩
    linear_combination h₂ - (c+1)*h₁
  · rintro ⟨rfl, hc⟩ x y
    linear_combination a*y*hc

/-- The determinant detects any kernel obstruction, including nonlinear
proposed maps on the target. -/
theorem kernel_criterion {a b : K} {f : K → K}
    (h : ∀ x y, a*y + b*(-x-y) = f (a*x+b*y)) :
    a^2 - a*b + b^2 = 0 := by
  have h0 : f 0 = 0 := by simpa using (h 0 0).symm
  have hv := h b (-a)
  rw [show a*b+b*(-a) = 0 by ring, h0] at hv
  linear_combination -hv

end Coefficients

section Abstract

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Even without the trace assumption, an eigenvalue of an operator of
order three is either one or a root of the third cyclotomic polynomial. -/
theorem period_three_eigenvalue (T : V →ₗ[K] V) {q : V} (hq : q ≠ 0)
    (h3 : T (T (T q)) = q) {c : K} (h : T q = c • q) :
    c = 1 ∨ c^2+c+1 = 0 := by
  have he : ((c-1)*(c^2+c+1)) • q = 0 := by
    rw [show (c-1)*(c^2+c+1) = c*(c*c) - 1 by ring, sub_smul, one_smul,
        mul_smul, mul_smul, ← h, ← map_smul, ← h, ← map_smul, ← map_smul, ← h, h3,
        sub_self]
  simpa only [mul_eq_zero, sub_eq_zero] using (smul_eq_zero.mp he).resolve_right hq

/-- No choice of coordinates or basis is used in the eigenvalue test. -/
theorem trace_eigenvalue (T : V →ₗ[K] V) {q : V} (hq : q ≠ 0)
    (hs : q + T q + T (T q) = 0) {c : K} (h : T q = c • q) :
    c^2 + c + 1 = 0 := by
  have he : (c^2 + c + 1) • q = 0 := by
    rw [h, map_smul, h] at hs
    rw [sq, add_smul, add_smul, mul_smul, one_smul, add_comm, ← add_assoc,
      add_right_comm q, add_assoc]
    exact (by rw [add_assoc] at hs; exact hs)
  exact (smul_eq_zero.mp he).resolve_right hq

end Abstract
end JacobianProjection

namespace GridComparison.P256

open JacobianProjection

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The complete CM coefficient field is allowed, even with denominators. -/
theorem cm_projection_no_descent (π : K) (hπ : π^2 - (t:K)*π + (pR:K) = 0)
    (T : V →ₗ[K] V) {q : V} (hq : q ≠ 0) (hs : q + T q + T (T q) = 0)
    (u v : ℚ) : T q ≠ ((u : K)+(v : K)*π) • q :=
  fun h => cm_no_third_root π hπ u v (trace_eigenvalue T hq hs h)

/-- An arbitrary third component could only contribute the identity. -/
theorem cm_projection_only_identity (π : K) (hπ : π^2 - (t:K)*π + (pR:K) = 0)
    (T : V →ₗ[K] V) {q : V} (hq : q ≠ 0) (h3 : T (T (T q)) = q)
    (u v : ℚ) (h : T q = ((u : K)+(v : K)*π) • q) :
    (u : K)+(v : K)*π = 1 :=
  (period_three_eigenvalue T hq h3 h).resolve_right (cm_no_third_root π hπ u v)

/-- A projection and its rotate are independent over the CM field. -/
theorem cm_projection_independent (π : K) (hπ : π^2 - (t:K)*π + (pR:K) = 0)
    (hbasis : ∀ c : K, ∃ u v : ℚ, c = (u:K)+(v:K)*π)
    (T : V →ₗ[K] V) {q : V} (hq : q ≠ 0) (hs : q + T q + T (T q) = 0)
    (a b : K) (h : a • q + b • T q = 0) : a = 0 ∧ b = 0 := by
  by_cases hz : b = 0
  · rw [hz, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right hq, hz⟩
  obtain ⟨u,v,he⟩ := hbasis (-a / b)
  apply False.elim
  apply cm_projection_no_descent π hπ T hq hs u v
  rw [← he, div_eq_inv_mul, mul_smul, neg_smul,
    ← eq_neg_of_add_eq_zero_right h, inv_smul_smul₀ hz]

end GridComparison.P256
end CompactDualSpectrum

#print axioms CompactDualSpectrum.projection_trace
#print axioms CompactDualSpectrum.JacobianProjection.row_criterion
#print axioms CompactDualSpectrum.JacobianProjection.kernel_criterion
#print axioms CompactDualSpectrum.GridComparison.P256.cm_projection_no_descent
#print axioms CompactDualSpectrum.GridComparison.P256.cm_projection_only_identity
#print axioms CompactDualSpectrum.GridComparison.P256.cm_projection_independent
