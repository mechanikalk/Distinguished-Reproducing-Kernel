import PrimeOrderBound
import PrimeOrbitProducts
import PrimeTraceOrder

/-!
# Many distinct residues from a short interval

Subsets of prime factors of one central binomial coefficient give distinct
products below the modulus. If all bases return at r, every such product
is a root of X^r - 1. The large coefficient is used for counting only.
-/

namespace CompactDualSpectrum

open Finset Polynomial

theorem trace_choose_lower {a k c : ℕ} (hc : 0 < c) (ha : c*k ≤ a) :
    c^k ≤ a.choose k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at ha
    cases a with
    | zero => omega
    | succ a =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq, pow_succ', mul_right_comm]
      exact Nat.mul_le_mul (by rw [Nat.mul_succ]; exact ha) (ih (by omega))

theorem trace_seed_pool {t : ℕ} (ht : 0 < t) :
    ∃ A : Finset ℕ, 2^(t-1) ≤ t * A.card ∧ ∀ a ∈ A, a.Prime ∧ a ≤ 2^t := by
  let m := 2^(t-1)
  have hm : 2*m = 2^t := by
    unfold m
    rw [← pow_succ', Nat.sub_add_cancel ht]
  let A := m.centralBinom.factorization.support
  have hpp (a : ℕ) : a ^ m.centralBinom.factorization a ≤ 2^t := by
    rw [← hm]
    exact Nat.pow_factorization_choose_le (by unfold m; positivity)
  have hmem {a : ℕ} (h : a ∈ A) : a ∈ m.centralBinom.primeFactors := by
    rwa [← Nat.support_factorization]
  have hsize : 2^m ≤ 2^(t * A.card) := by
    rw [pow_mul]
    refine (two_pow_le_centralBinom m).trans ?_
    calc
      _ = ∏ a ∈ A, a ^ m.centralBinom.factorization a :=
        (Nat.prod_factorization_pow_eq_self (Nat.centralBinom_ne_zero m)).symm
      _ ≤ _ := prod_le_pow_card _ _ _ (fun a _ => hpp a)
  refine ⟨A, le_of_not_gt fun h => (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h).not_ge hsize, ?_⟩
  intro a ha
  exact ⟨Nat.prime_of_mem_primeFactors (hmem ha),
    (Nat.le_self_pow (Finsupp.mem_support_iff.mp ha) a).trans (hpp a)⟩

private theorem prime_subset_unique {A : Finset ℕ} (hA : ∀ a ∈ A, Nat.Prime a)
    {S T : Finset ℕ} (hS : S ⊆ A) (hT : T ⊆ A) (he : S.prod id = T.prod id) : S = T := by
  have hsub {U V : Finset ℕ} (hu : U ⊆ A) (hv : V ⊆ A) (h : U.prod id = V.prod id) :
      U ⊆ V := by
    intro a ha
    have hp := hA a (hu ha)
    have hd : a ∣ V.prod id := h ▸ dvd_prod_of_mem id ha
    obtain ⟨b, hb, hab⟩ := (hp.prime.dvd_finset_prod_iff id).mp hd
    have heq : a = b := (Nat.prime_dvd_prime_iff_eq hp (hA b (hv hb))).mp hab
    exact heq.symm ▸ hb
  exact Subset.antisymm (hsub hS hT he) (hsub hT hS he.symm)

/-- A direct bound in the prime field. There is no need to construct
the exponentially large family of products in the algorithm. -/
theorem trace_seed_root_bound {n r B k : ℕ} [Fact n.Prime] (hr : 0 < r)
    {A : Finset ℕ} (ha : ∀ a ∈ A, Nat.Prime a ∧ a ≤ B)
    (hb : B^k < n) (hall : ∀ a ∈ A, (a : ZMod n)^r = 1) :
    A.card.choose k ≤ r := by
  let S := A.powersetCard k
  let f (s : Finset ℕ) := ((s.prod id : ℕ) : ZMod n)
  have small {s : Finset ℕ} (hs : s ∈ S) : s.prod id < n := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    exact (prod_le_pow_card s id B fun a h => (ha a (hsub h)).2).trans_lt
      (by rwa [hcard])
  have hinj : Set.InjOn f (↑S : Set (Finset ℕ)) := by
    intro s hs t ht he
    apply prime_subset_unique (fun a h => (ha a h).1) (mem_powersetCard.mp hs).1
      (mem_powersetCard.mp ht).1
    have hv := congrArg ZMod.val he
    change ((s.prod id : ℕ) : ZMod n).val = ((t.prod id : ℕ) : ZMod n).val at hv
    rwa [ZMod.val_natCast_of_lt (small hs), ZMod.val_natCast_of_lt (small ht)] at hv
  let P : (ZMod n)[X] := X^r - X^0
  have hdeg : P.natDegree = r := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X_pow] using hr
  have hne : P ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    omega
  have hroots : (S.image f).val ⊆ P.roots := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_val.mp hx)
    apply (mem_roots hne).mpr
    simp only [IsRoot, P, eval_sub, eval_pow, eval_X, pow_zero, eval_one, sub_eq_zero]
    change ((s.prod id : ℕ) : ZMod n)^r = 1
    rw [Nat.cast_prod, ← prod_pow]
    exact prod_eq_one (fun a h => hall a ((mem_powersetCard.mp hs).1 h))
  have h := card_le_degree_of_subset_roots hroots
  rw [card_image_iff.mpr hinj, hdeg] at h
  simpa only [S, card_powersetCard] using h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_choose_lower
#print axioms CompactDualSpectrum.trace_seed_pool
#print axioms CompactDualSpectrum.trace_seed_root_bound
