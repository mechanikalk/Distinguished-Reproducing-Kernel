import Mathlib.Data.Fintype.BigOperators

namespace CompactDualSpectrum

/-- At least half of the base-four digit vectors have sum at most half the maximum.
The digitwise complement sends every vector above the cutoff to one below it. -/
theorem digit_count (I : Type*) [Fintype I] :
    ∃ B : Finset (I → Fin 4), 4 ^ Fintype.card I ≤ 2 * B.card ∧
      ∀ e ∈ B, 2 * (∑ i : I, (e i).val) ≤ 3 * Fintype.card I := by
  classical
  let weight (e : I → Fin 4) := ∑ i : I, (e i).val
  let complement (e : I → Fin 4) := fun i => (e i).rev
  let B := Finset.univ.filter (fun e => 2 * weight e ≤ 3 * Fintype.card I)
  have hsum (e : I → Fin 4) : weight e + weight (complement e) = 3 * Fintype.card I := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : I, 3 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [complement, Fin.val_rev]
        omega
      _ = 3 * Fintype.card I := by simp [Nat.mul_comm]
  have hcover : Finset.univ ⊆ B ∪ B.image complement := by
    intro e _
    apply Finset.mem_union.mpr
    by_cases he : 2 * weight e ≤ 3 * Fintype.card I
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    · right
      have := hsum e
      refine Finset.mem_image.mpr ⟨complement e, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · funext i
        exact Fin.rev_rev _
  refine ⟨B, ?_, fun _ he => (Finset.mem_filter.mp he).2⟩
  calc
    4 ^ Fintype.card I = (Finset.univ : Finset (I → Fin 4)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ (B ∪ B.image complement).card := Finset.card_le_card hcover
    _ ≤ B.card + (B.image complement).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * B.card := (Nat.two_mul _).symm

end CompactDualSpectrum

#print axioms CompactDualSpectrum.digit_count
