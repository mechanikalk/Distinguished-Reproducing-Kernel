import PrimeProjectiveSolinas
import Mathlib.Algebra.Module.Basic

/-!
# What the cubic relation says on the Frobenius fixed locus

Use the relation X² = tX − p in the quadratic ring. At a fixed point X
acts as one. The two coefficients of each reduced power sum to one
modulo p + 1 − t, so this relation is satisfied by every multiple.
-/

namespace CompactDualSpectrum.PrimeDistance.Solinas

/-- Exact factorization after substituting the rational action X = 1. -/
theorem cubic_defect (p t : ℤ) :
    (t^2-p) - p*t - 1 = -(t+1)*(p+1-t) := by ring

/-- Coefficients of X^j on the basis 1, X. -/
def reduced (p t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | j+1 => let z := reduced p t j
           (-p*z.2, z.1 + t*z.2)

theorem power_identity {K : Type*} [CommRing K] (p t : ℤ) (X : K)
    (h : X^2 - (t:K)*X + (p:K) = 0) (j : ℕ) :
    X^j = ((reduced p t j).1:K) + ((reduced p t j).2:K)*X := by
  induction j with
  | zero => simp [reduced]
  | succ j ih =>
    rw [pow_succ, ih, reduced]
    dsimp only
    push_cast
    linear_combination ((reduced p t j).2:K) * h

theorem power_defect (p t : ℤ) (j : ℕ) :
    p+1-t ∣ (reduced p t j).1 + (reduced p t j).2 - 1 := by
  induction j with
  | zero => simp [reduced]
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z-(reduced p t j).2,?_⟩
    rw [reduced]
    dsimp only
    linear_combination hz

/-- Every scalar multiple of a fixed point satisfies the same identity.
The assumptions are explicit. This theorem uses no complexity assumption. -/
theorem all_multiples {A : Type*} [AddCommGroup A] (p t : ℤ)
    (F : A →+ A) (G : A) (hG : F G = G) (hn : (p+1-t) • G = 0)
    (j : ℕ) (k : ℤ) :
    (reduced p t j).1 • (k • G) + (reduced p t j).2 • F (k • G) = k • G := by
  obtain ⟨z,hz⟩ := power_defect p t j
  have hzero : (p+1-t) • (k • G) = 0 := by
    rw [← mul_smul, mul_comm, mul_smul, hn, smul_zero]
  rw [map_zsmul,hG,← add_smul,sub_eq_iff_eq_add.mp hz,add_smul,one_smul,
    mul_comm (p+1-t),mul_smul,hzero,smul_zero,zero_add]

theorem p256_all_multiples {A : Type*} [AddCommGroup A] (F : A →+ A)
    (G : A) (hG : F G = G) (hn : groupOrder • G = 0) (j : ℕ) (k : ℤ) :
    (reduced field trace j).1 • (k • G) +
      (reduced field trace j).2 • F (k • G) = k • G := by
  apply all_multiples field trace F G hG _ j k
  rwa [show field + 1 - trace = groupOrder by unfold trace; ring]

/-- The sign of Frobenius is lost under conjugation. -/
theorem sign_blind {R : Type*} [Ring R] (F M U : R) :
    (-F)*M*(-U) = F*M*U := by rw [neg_mul,neg_mul_neg]

/-- The two signed traces yield the same projective numerator and
different candidate orders. The geometric twist statement is external. -/
theorem sign_check :
    (-trace)^2 = trace^2 ∧
    (field+1-trace) % 81 = 61 ∧ (field+1+trace) % 81 = 30 ∧
    (trace^2-field) % 81 = 54 ∧
    (4*((field+1+trace)-7)) % 81 = 11 := by decide +kernel

end CompactDualSpectrum.PrimeDistance.Solinas

#print axioms CompactDualSpectrum.PrimeDistance.Solinas.cubic_defect
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.power_identity
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.power_defect
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.all_multiples
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.p256_all_multiples
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.sign_blind
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.sign_check

