import PrimeOrbitProducts
import PrimeDigitCount

/-!
Power products with bounded multiplicities in the AKS counting argument.
Interpolation recovers the polynomial from its values on the orbit. The
multiplicity at each negative shift then recovers the corresponding digit.
-/

namespace CompactDualSpectrum

open Finset Polynomial

/-- The factor at a particular shift is the only one vanishing at its negative. -/
private theorem digit_multiplicity {K : Type*} [Field K] {A : Finset K}
    {d : ℕ} (e : A → Fin d) (a : A) :
    rootMultiplicity (-(a : K)) (∏ b : A, (X - C (-(b : K))) ^ (e b).val) = (e a).val := by
  classical
  let P (b : A) : K[X] := (X - C (-(b : K))) ^ (e b).val
  let R := ∏ b ∈ univ.erase a, P b
  have hR : ¬R.IsRoot (-(a : K)) := by
    rw [IsRoot.def, show R = ∏ b ∈ univ.erase a, P b from rfl, eval_prod]
    apply prod_ne_zero_iff.mpr
    intro b hb
    rw [show P b = (X - C (-(b : K))) ^ (e b).val from rfl, eval_pow, eval_sub, eval_X,
      eval_C]
    apply pow_ne_zero
    exact sub_ne_zero.mpr fun h ↦ (mem_erase.mp hb).1 (Subtype.ext (neg_inj.mp h).symm)
  have hne : R ≠ 0 := fun he ↦ hR (by rw [he, IsRoot.def, eval_zero])
  change rootMultiplicity (-(a : K)) (∏ b : A, P b) = _
  rw [← prod_erase_mul univ P (mem_univ a)]
  change rootMultiplicity (-(a : K)) (R * (X - C (-(a : K))) ^ (e a).val) = _
  rw [rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero hR, zero_add]

/-- Two digit vectors of total weight below the point count are determined
by their product values on those points, in any characteristic. -/
theorem digit_products_inj {K : Type*} [Field K] {A S : Finset K}
    {d : ℕ} {e f : A → Fin d}
    (he : (∑ a : A, (e a).val) < S.card) (hf : (∑ a : A, (f a).val) < S.card)
    (h : ∀ w ∈ S, (∏ a : A, (w + (a : K)) ^ (e a).val) =
      ∏ a : A, (w + (a : K)) ^ (f a).val) : e = f := by
  let P (t : A → Fin d) : K[X] := ∏ a : A, (X - C (-(a : K))) ^ (t a).val
  have hdeg (t : A → Fin d) : (P t).natDegree = ∑ a : A, (t a).val := by
    unfold P
    rw [natDegree_prod _ _ (fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  have heq : P e = P f := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
    · intro w hw
      simpa only [P, eval_prod, eval_pow, eval_sub, eval_X, eval_C, sub_neg_eq_add]
        using h w hw
    · rw [hdeg, hdeg]
      exact max_lt he hf
  funext a
  apply Fin.ext
  change (e a).val = (f a).val
  exact (digit_multiplicity e a).symm.trans
    ((congrArg (rootMultiplicity (-(a : K))) heq).trans (digit_multiplicity f a))

/-- Any finite collection of digit vectors below the degree threshold
supplies distinct roots of `X ^ v - X ^ u`. -/
theorem digit_products_card_le {K : Type*} [Field K] {A S : Finset K}
    {d : ℕ} (B : Finset (A → Fin d)) (hB : ∀ e ∈ B, (∑ a : A, (e a).val) < S.card)
    {z : K} {u v : ℕ} (huv : u < v)
    (hcol : ∀ a ∈ A, (z + a) ^ u = (z + a) ^ v)
    (hprop : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ A, (z + a) ^ m = w + a) :
    B.card ≤ v := by
  classical
  let F (e : A → Fin d) := ∏ a : A, (z + (a : K)) ^ (e a).val
  have hinj : Set.InjOn F (↑B : Set (A → Fin d)) := by
    intro e he f hf hef
    refine digit_products_inj (hB e he) (hB f hf) (fun w hw ↦ ?_)
    obtain ⟨m, hm⟩ := hprop w hw
    have transfer (t : A → Fin d) :
        F t ^ m = ∏ a : A, (w + (a : K)) ^ (t a).val := by
      unfold F
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [pow_right_comm, hm a a.property]
    rw [← transfer e, ← transfer f, hef]
  let Q : K[X] := X ^ v - X ^ u
  have hdeg : Q.natDegree = v := by
    unfold Q
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X_pow] using huv
  have hne : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (Nat.zero_lt_of_lt huv).ne hdeg
  have hroots : (B.image F).val ⊆ Q.roots := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    apply (mem_roots hne).mpr
    rw [IsRoot, show Q = X ^ v - X ^ u from rfl, eval_sub, eval_pow, eval_pow, eval_X,
      sub_eq_zero]
    unfold F
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [pow_right_comm _ _ v, pow_right_comm _ _ u, hcol a a.property]
  have hcard := card_le_degree_of_subset_roots hroots
  rwa [Finset.card_image_iff.mpr hinj, hdeg] at hcard

/-- At least half of the vectors of digits zero through three have weight at
most `3 * A.card / 2`. Each gives a distinct root under the orbit hypotheses. -/
theorem digit_products_bound {K : Type*} [Field K] {A S : Finset K}
    (h : 3 * A.card < 2 * S.card) {z : K} {u v : ℕ} (huv : u < v)
    (hcol : ∀ a ∈ A, (z + a) ^ u = (z + a) ^ v)
    (hprop : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ A, (z + a) ^ m = w + a) :
    4 ^ A.card ≤ 2 * v := by
  obtain ⟨B, hcard, hweight⟩ := digit_count A
  rw [Fintype.card_coe] at hcard hweight
  have hB (e) (he : e ∈ B) : (∑ a : A, (e a).val) < S.card :=
    Nat.lt_of_mul_lt_mul_left ((hweight e he).trans_lt h)
  exact hcard.trans (Nat.mul_le_mul_left 2 (digit_products_card_le B hB huv hcol hprop))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.digit_products_inj
#print axioms CompactDualSpectrum.digit_products_card_le
#print axioms CompactDualSpectrum.digit_products_bound
