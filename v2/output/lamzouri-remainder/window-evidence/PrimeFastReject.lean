import Mathlib.FieldTheory.Finite.Basic

/-!
An inexpensive necessary condition before the cyclic polynomial checks.
The modular products are computed by repeated squaring. Passing the check
alone is insufficient for primality, as the composite 341 illustrates.
-/

namespace CompactDualSpectrum

/-- Binary exponentiation of two, reducing in `ZMod n` at each multiplication. -/
def aksTwoPowMod (n e : ℕ) : ZMod n :=
  if e = 0 then 1
  else
    let half := aksTwoPowMod n (e / 2)
    let square := half * half
    if e % 2 = 0 then square else square * 2
termination_by e
decreasing_by omega

theorem aksTwoPowMod_eq (n e : ℕ) : aksTwoPowMod n e = (2 : ZMod n) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [aksTwoPowMod]
    split
    · subst e
      exact (pow_zero _).symm
    dsimp only
    rw [ih (e / 2) (by omega), ← pow_add]
    split
    · rw [show e / 2 + e / 2 = e by omega]
    · rw [← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- Base-two Fermat precheck. The full test still needs to exclude one. -/
def aksFastPass (n : ℕ) : Bool :=
  decide (n = 2 ∨ n % 2 = 1 ∧ aksTwoPowMod n (n - 1) = 1)

theorem aksFastPass_iff (n : ℕ) :
    aksFastPass n = true ↔ n = 2 ∨ Odd n ∧ (2 : ZMod n) ^ (n - 1) = 1 := by
  rw [aksFastPass, decide_eq_true_eq, Nat.odd_iff, aksTwoPowMod_eq]

/-- A failed precheck rules out primality. -/
theorem aksFastPass_prime {n : ℕ} (hp : n.Prime) : aksFastPass n = true := by
  rw [aksFastPass_iff]
  by_cases he : n = 2
  · exact Or.inl he
  have ho := hp.odd_of_ne_two he
  refine Or.inr ⟨ho, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.pow_card_sub_one_eq_one hp ho.coprime_two_left)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aksTwoPowMod_eq
#print axioms CompactDualSpectrum.aksFastPass_iff
#print axioms CompactDualSpectrum.aksFastPass_prime
