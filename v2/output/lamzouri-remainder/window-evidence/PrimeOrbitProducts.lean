import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset

/-!
# Counting products of linear factors along a power orbit

Each subset of shifts gives a polynomial of degree at most the number of
shifts. Distinct subsets remain distinguishable on any larger set of points.
If powers of the shifted base realize all these points simultaneously, a
collision of two exponents forces a lower bound on the larger exponent.
-/

namespace CompactDualSpectrum

open Finset Polynomial

/-- Products indexed by subsets are determined by their values at more
points than the maximum possible degree. -/
theorem orbit_products_inj {K : Type*} [Field K] {A S : Finset K}
    (h : A.card < S.card) {B C : Finset K} (hB : B ⊆ A) (hC : C ⊆ A)
    (he : ∀ z ∈ S, (∏ a ∈ B, (z + a)) = ∏ a ∈ C, (z + a)) : B = C := by
  let P (T : Finset K) : K[X] := ∏ a ∈ T, (X - Polynomial.C (-a))
  have hdeg (T : Finset K) : (P T).natDegree = T.card :=
    natDegree_finset_prod_X_sub_C_eq_card T (fun a ↦ -a)
  have hev (T : Finset K) (z : K) : (P T).eval z = ∏ a ∈ T, (z + a) := by
    simp [P, eval_prod]
  have heq : P B = P C := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
    · intro z hz
      rw [hev, hev, he z hz]
    · rw [hdeg, hdeg]
      exact lt_of_le_of_lt (max_le (card_le_card hB) (card_le_card hC)) h
  have hmem (T : Finset K) (x : K) : (P T).eval (-x) = 0 ↔ x ∈ T := by
    simp [hev, prod_eq_zero_iff, neg_add_eq_zero]
  ext x
  rw [← hmem, ← hmem, heq]

/-- Each subset gives a distinct root of X^v − X^u. No cancellation of
shifted factors is needed, so the assertion also covers vanishing factors. -/
theorem orbit_products_bound {K : Type*} [Field K] {A S : Finset K}
    (h : A.card < S.card) {z : K} {u v : ℕ} (huv : u < v)
    (hcol : ∀ a ∈ A, (z + a) ^ u = (z + a) ^ v)
    (hprop : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ A, (z + a) ^ m = w + a) :
    2 ^ A.card ≤ v := by
  classical
  let f (T : Finset K) := ∏ a ∈ T, (z + a)
  have hinj : Set.InjOn f (↑A.powerset : Set (Finset K)) := by
    intro B hB C hC hBC
    have hBA := mem_powerset.mp hB
    have hCA := mem_powerset.mp hC
    refine orbit_products_inj h hBA hCA (fun w hw ↦ ?_)
    obtain ⟨m, hm⟩ := hprop w hw
    have transfer (T : Finset K) (hT : T ⊆ A) : f T ^ m = ∏ a ∈ T, (w + a) := by
      unfold f
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun a ha ↦ hm a (hT ha))
    rw [← transfer B hBA, ← transfer C hCA, hBC]
  let Q : K[X] := X ^ v - X ^ u
  have hdeg : Q.natDegree = v := by
    unfold Q
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X_pow] using huv
  have hne : Q ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    exact (Nat.zero_lt_of_lt huv).ne hdeg
  have hroots : (A.powerset.image f).val ⊆ Q.roots := by
    intro x hx
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    apply (mem_roots hne).mpr
    rw [IsRoot, show Q = X ^ v - X ^ u from rfl, eval_sub, eval_pow, eval_pow, eval_X,
      sub_eq_zero]
    unfold f
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun a ha ↦ (hcol a (mem_powerset.mp hB ha)).symm)
  have hcard := card_le_degree_of_subset_roots hroots
  rwa [Finset.card_image_iff.mpr hinj, Finset.card_powerset, hdeg] at hcard

end CompactDualSpectrum

#print axioms CompactDualSpectrum.orbit_products_inj
#print axioms CompactDualSpectrum.orbit_products_bound
