import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solinas modulus and the scale-independent cubic condition

These are identities and residue checks. Existence of curves with the
comparison traces is a separate application of Waterhouse's theorem.
-/

namespace CompactDualSpectrum.PrimeDistance.Solinas

def field : ℤ := 115792089210356248762697446949407573530086143415290314195533631308867097853951
def groupOrder : ℤ := 115792089210356248762697446949407573529996955224135760342422259061068512044369
def trace : ℤ := field + 1 - groupOrder

def sparse (x : ℤ) := x^8 - x^7 + x^6 + x^3 - 1

theorem radix :
    field = sparse (2^32) ∧ field = 2^256 - 2^224 + 2^192 + 2^96 - 1 ∧
    (2^32 : ℤ) % 243 = 130 ∧ (sparse 130) % 243 = 166 ∧ field % 243 = 166 :=
  by decide +kernel

theorem primary_residues :
    field % 81 = 4 ∧ groupOrder % 81 = 61 ∧ trace % 81 = 25 ∧
    (trace^2 - field) % 81 = 54 ∧ 9 < groupOrder ∧ groupOrder.toNat.Coprime 3 :=
  by decide +kernel

def ExactThree (x : ℤ) (k : ℕ) : Prop := 3^k ∣ x ∧ ¬3^(k+1) ∣ x
instance (x : ℤ) (k : ℕ) : Decidable (ExactThree x k) := by unfold ExactThree; infer_instance

theorem exact_depths :
    ExactThree (field-4) 4 ∧ ExactThree (groupOrder-7) 3 ∧
      ExactThree (trace+2) 3 ∧ ExactThree (trace^2-field) 3 :=
  by decide +kernel

/-- The separate contributions from the field and the group order. -/
theorem trace_expansion (p n : ℤ) :
    (p+1-n)^2-p = 4*(n-7) - 5*(p-4) + ((p-4)-(n-7))^2 := by ring

theorem field_order_congruence (p n : ℤ) (hp : 81 ∣ p-4) (hn : 9 ∣ n-7) :
    81 ∣ ((p+1-n)^2-p) - 4*(n-7) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hn
  rw [trace_expansion,ha,hb]
  exact ⟨(9*a-b)^2 - 5*a,by ring⟩

/-- For a Frobenius root X with characteristic equation X²−tX+p=0,
the coefficient of X in X³ is t²−p. -/
theorem cubic {K : Type*} [CommRing K] (X t p : K)
    (h : X^2 - t*X + p = 0) : X^3 = (t^2-p)*X - p*t := by
  linear_combination (X+t)*h

/-- The projective scalar (trace²/determinant) is independent of the
chosen common scale. The expression on the left is cross-multiplied. -/
theorem scale_identity {K : Type*} [CommRing K] (s t p : K) :
    (s*t)^2 * p = t^2 * (s^2*p) := by ring

theorem phase_identity {K : Type*} [CommRing K] (L X Y : K) (h : L*Y = X) :
    (L^2+L+1)*Y^2 = (X+Y)^2-X*Y := by
  rw [← h]
  ring

/-- The same field admits different cubic depths at the level of
ordinary Hasse-admissible traces with the same local square class. -/
def Comparison (u : ℤ) (k : ℕ) : Prop :=
  0 < u ∧ u < field ∧ u^2 < 4*field ∧ (4*field-u^2)%9 = 3 ∧
  u%9 = trace%9 ∧ ExactThree (u^2-field) k

instance (u : ℤ) (k : ℕ) : Decidable (Comparison u k) := by
  unfold Comparison
  infer_instance

theorem same_field :
    Comparison (trace+18) 2 ∧ Comparison trace 3 ∧ Comparison (trace+54) 4 :=
  by decide +kernel

end CompactDualSpectrum.PrimeDistance.Solinas

#print axioms CompactDualSpectrum.PrimeDistance.Solinas.radix
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.primary_residues
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.exact_depths
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.trace_expansion
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.field_order_congruence
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.cubic
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.scale_identity
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.phase_identity
#print axioms CompactDualSpectrum.PrimeDistance.Solinas.same_field

