import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# A degree bound from the opposite-point relation

Clearing the denominators at t and -t gives a polynomial vanishing on
all nonzero inputs. Below the degree threshold that polynomial vanishes
identically, forcing a relation at zero. A denominator nonzero at zero
then forces the value there to be half the sum on opposite pairs.
-/

namespace CompactDualSpectrum.Readout

open Polynomial

/-- Count the distinct roots contributed by all inputs other than zero. -/
theorem off_zero_root_bound {A : Type*} [Finite A] [Zero A] (t : A → ℂ)
    (ht : Function.Injective t) (R : Polynomial ℂ) (hn : R ≠ 0)
    (h : ∀ x, x ≠ 0 → R.eval (t x) = 0) : Nat.card A - 1 ≤ R.natDegree := by
  classical
  letI := Fintype.ofFinite A
  have hcard : Fintype.card {x : A // x ≠ 0} = Nat.card A - 1 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : A => x = 0)
  rw [← hcard]
  by_contra! hlt
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero R
    (ht.comp Subtype.val_injective) (fun x => h x.val x.property) hlt)

/-- Low degree forces the opposite-point identity to extend to zero after
clearing denominators, even if the original data omit the origin. -/
theorem parity_extension {A : Type*} [Finite A] [AddCommGroup A]
    (t : A → ℂ) (ht : Function.Injective t) (ht0 : t 0 = 0)
    (htn : ∀ x, t (-x) = -t x) (u : A → ℂ) (c : ℂ)
    (hu : ∀ x, x ≠ 0 → u x + u (-x) = c) (P Q : Polynomial ℂ)
    (hr : ∀ x, x ≠ 0 → P.eval (t x) = u x * Q.eval (t x))
    (hd : max P.natDegree Q.natDegree + Q.natDegree < Nat.card A - 1) :
    Q.eval 0 = 0 ∨ 2 * P.eval 0 = c * Q.eval 0 := by
  let R := P * Q.comp (-X) + P.comp (-X) * Q - C c * Q * Q.comp (-X)
  have hroot (x : A) (hx : x ≠ 0) : R.eval (t x) = 0 := by
    simp only [R, eval_sub, eval_add, eval_mul, eval_comp, eval_neg, eval_X, eval_C]
    rw [← htn x, hr x hx, hr (-x) (neg_ne_zero.mpr hx), ← hu x hx]
    ring
  have hR : R = 0 := by
    by_contra hn
    apply hd.not_ge
    apply (off_zero_root_bound t ht R hn hroot).trans
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · exact natDegree_mul_le_of_le (le_max_left _ _) (by simp [natDegree_comp])
    · exact natDegree_mul_le_of_le (by simp [natDegree_comp]) le_rfl
    · exact natDegree_mul_le_of_le (natDegree_mul_le.trans (by simp))
        (by simp [natDegree_comp])
  have h : (2 * P.eval 0 - c * Q.eval 0) * Q.eval 0 = 0 := by
    calc
      _ = R.eval (t 0) := by
        simp only [R, ht0, eval_sub, eval_add, eval_mul, eval_comp, eval_neg, eval_X, eval_C,
          neg_zero]
        ring
      _ = 0 := by rw [hR, eval_zero]
  rwa [mul_eq_zero, sub_eq_zero, or_comm] at h

theorem parity_bound {A : Type*} [Finite A] [AddCommGroup A]
    (t : A → ℂ) (ht : Function.Injective t) (ht0 : t 0 = 0)
    (htn : ∀ x, t (-x) = -t x) (u : A → ℂ) (hu0 : u 0 = 0)
    (c : ℂ) (hc : c ≠ 0) (hu : ∀ x, x ≠ 0 → u x + u (-x) = c)
    (P Q : Polynomial ℂ) (hq : ∀ x, Q.eval (t x) ≠ 0)
    (hr : ∀ x, P.eval (t x) = u x * Q.eval (t x)) :
    Nat.card A - 1 ≤ max P.natDegree Q.natDegree + Q.natDegree := by
  by_contra! hd
  have hq0 := hq 0
  have hp0 := hr 0
  rw [ht0] at hq0
  rw [ht0, hu0, zero_mul] at hp0
  have h := (parity_extension t ht ht0 htn u c hu P Q (fun x _ => hr x) hd).resolve_left hq0
  rw [hp0, mul_zero] at h
  exact mul_ne_zero hc hq0 h.symm

#print axioms off_zero_root_bound
#print axioms parity_extension
#print axioms parity_bound

end CompactDualSpectrum.Readout
