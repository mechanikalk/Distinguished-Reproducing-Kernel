import Mathlib.Data.Fintype.Card
import Mathlib.Order.MinMax

/-!
# What one relabelled ultrametric distance can distinguish

The triangle obstruction applies to any symmetric ultrametric, including
pseudoultrametrics. No translation law, monotonicity of the relabelling,
or injectivity of the point assignment is required. For comparisons with
a single anchor there is a separate counting obstruction.
-/

namespace CompactDualSpectrum.PrimeDistance

section Triangle

variable {X R : Type*} [LinearOrder R] (d : X → X → R)
  (sym : ∀ x y, d x y = d y x)
  (ultra : ∀ x y z, d x z ≤ max (d x y) (d y z))

include sym ultra

/-- Two of the three sides of every triangle have the same label. -/
theorem repeated_triangle_label {T : Type*} (label : R → T) (x y z : X) :
    label (d x y) = label (d y z) ∨ label (d x y) = label (d x z) ∨
      label (d y z) = label (d x z) := by
  rcases lt_trichotomy (d x y) (d y z) with h|h|h
  · right
    right
    apply congrArg label
    have hs := ultra y x z
    rw [sym y x, le_max_iff] at hs
    exact le_antisymm (hs.resolve_left (not_le_of_gt h))
      ((ultra x y z).trans (max_le h.le le_rfl))
  · exact Or.inl (congrArg label h)
  · right
    left
    apply congrArg label
    have hs := ultra x z y
    rw [sym z y, le_max_iff] at hs
    exact le_antisymm (hs.resolve_right (not_le_of_gt h))
      ((ultra x y z).trans (max_le le_rfl h.le))

/-- Three target labels 1, 2, 3 cannot be recovered by a uniform rule. -/
theorem no_triangle_one_two_three (label : R → ℕ) (x y z : X) :
    ¬ (label (d x y) = 1 ∧ label (d y z) = 2 ∧ label (d x z) = 3) := by
  rintro ⟨h₁,h₂,h₃⟩
  have h := repeated_triangle_label d sym ultra label x y z
  rw [h₁,h₂,h₃] at h
  exact (by decide : ¬ ((1:ℕ) = 2 ∨ (1:ℕ) = 3 ∨ (2:ℕ) = 3)) h

end Triangle

/-- Distinguishing counts 0 through m from a single measurement with
2r+1 possible values requires at least m+1 such values. -/
theorem anchor_capacity {m r : ℕ} (measure : Fin (m+1) → Fin (2*r+1))
    (label : Fin (2*r+1) → ℕ) (h : ∀ i, label (measure i) = i.val) :
    m ≤ 2*r := by
  have hi : Function.Injective measure := by
    intro i j he
    apply Fin.ext
    rw [← h i, ← h j, he]
  have hc := Fintype.card_le_of_injective measure hi
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact Nat.le_of_succ_le_succ hc

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.repeated_triangle_label
#print axioms CompactDualSpectrum.PrimeDistance.no_triangle_one_two_three
#print axioms CompactDualSpectrum.PrimeDistance.anchor_capacity

