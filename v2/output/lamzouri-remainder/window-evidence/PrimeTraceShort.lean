import PrimeTraceWitness

/-!
# An interval depending on the target period alone

For the component q in n−1 = m q, a witness only needs to escape m.
This lets a recursive algorithm charge work to the bits removed at each
level, even when the child is nearly as large as the parent.
-/

namespace CompactDualSpectrum

open Finset Polynomial

private theorem small_escape {n r : ℕ} [Fact n.Prime] (hr : 0 < r)
    (hle : r+1 < n) : ∃ a : ℕ, 0 < a ∧ a ≤ r+1 ∧ (a : ZMod n)^r ≠ 1 := by
  by_contra! hall
  let S := Finset.range (r+1)
  let f (a : ℕ) := ((a+1 : ℕ) : ZMod n)
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have h := congrArg ZMod.val he
    unfold f at h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
    omega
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
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_val.mp hx)
    apply (mem_roots hne).mpr
    simp only [IsRoot, P, eval_sub, eval_pow, eval_X, pow_zero, eval_one, sub_eq_zero]
    exact hall (a+1) (by omega) (mem_range.mp ha)
  have h := card_le_degree_of_subset_roots hroots
  rw [card_image_iff.mpr hinj, hdeg, show S = range (r+1) from rfl, card_range] at h
  omega

theorem trace_short_escape {n r : ℕ} [Fact n.Prime] (hn : 5 ≤ n) (hr : 0 < r)
    (hs : r ≤ n.sqrt) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ a ≤ 4096*(2*aksBits r)^2 ∧ (a : ZMod n)^r ≠ 1 := by
  by_cases h : n.log2 ≤ 2*aksBits r
  · obtain ⟨a,ha,hb,he⟩ := trace_seed_escape hn hr hs
    unfold traceSeedLimit at hb
    exact ⟨a,ha,by omega,(le_min_iff.mp hb).2.trans
      (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left h 2)),he⟩
  have hpow : 2^(2*aksBits r) < n := (Nat.pow_lt_pow_of_lt (by decide : 1 < 2)
    (lt_of_not_ge h)).trans_le (Nat.log2_self_le (by omega))
  have hu : r < 2^aksBits r := Nat.lt_log2_self
  by_cases hl : 18 ≤ 2*aksBits r
  · obtain ⟨t,k,c,ht,hk,hb,hw,he,hc⟩ := trace_seed_blocks hl
    obtain ⟨A,hA,hpA⟩ := trace_seed_pool ht
    have hlt : (2^t)^k < n := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) hw).trans_lt hpow
    by_contra! hall
    have hroot := trace_seed_root_bound hr hpA hlt (fun a ha =>
      hall a (hpA a ha).1.pos (((hpA a ha).2.trans
        (Nat.le_self_pow hk.ne' _)).trans_lt hlt) ((hpA a ha).2.trans hb))
    have hcount : 2^c*k ≤ A.card := Nat.le_of_mul_le_mul_right
      ((hc.trans hA).trans (le_of_eq (mul_comm t A.card))) ht
    have hlow := (trace_choose_lower (by positivity) hcount).trans hroot
    rw [← pow_mul] at hlow
    exact hu.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : aksBits r ≤ c*k)).trans hlow)
  · have hb : r+1 < n := by have := traceOrder_size hn; omega
    obtain ⟨a,ha,hb',he⟩ := small_escape hr hb
    have h8 : aksBits r ≤ 8 := by omega
    have ht := hu.trans_le (Nat.pow_le_pow_right (by decide) h8)
    have hx : 1 ≤ 2*aksBits r := by unfold aksBits; omega
    have := Nat.pow_le_pow_left hx 2
    exact ⟨a,ha,by omega,by omega,he⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.trace_short_escape
