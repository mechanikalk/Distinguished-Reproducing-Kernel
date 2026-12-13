import PrimeReadout

/-!
# Two Fourier modes suffice for the signed parameter

Pairing even and odd powers makes the two opposite modes share a
strictly positive rational factor. Their difference over their sum
recovers the signed response on every projective representative.
-/

noncomputable section
namespace CompactDualSpectrum.Readout
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Seventy
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private theorem pair_sum (t : ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), t^i =
      (1 + t) * ∑ i ∈ Finset.range m, (t^2)^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, pow_succ, pow_mul]
    ring

private def evenPart (t : ℂ) : ℂ := ∑ i ∈ Finset.range 35, (t^2)^i

private theorem even_nonzero (t : ℚ) : evenPart (t : ℂ) ≠ 0 := by
  have hp : 0 < ∑ i ∈ Finset.range 35, (t^2)^i := by
    apply Finset.sum_pos'
    · exact fun i _ => pow_nonneg (sq_nonneg _) _
    · exact ⟨0, by simp, by simp⟩
  unfold evenPart
  exact_mod_cast hp.ne'

private theorem zeroth (P : P256.E.Point) :
    vector P 0 = (1 + Direct.tag 2 P) * evenPart (Direct.tag 2 P) := by
  rw [vector, dft_apply]
  simp only [raw_power, Fin.val_zero, Nat.mul_zero, pow_zero, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => Direct.tag 2 P ^ i) 70]
  exact pair_sum _ 35

private theorem opposite (P : P256.E.Point) :
    vector P 35 = (1 - Direct.tag 2 P) * evenPart (Direct.tag 2 P) := by
  have hn : vector (-P) 0 = vector P 35 := by simpa using vector_neg P 0
  rw [← hn, zeroth]
  simp only [Direct.tag, Direct.signed_neg, Rat.cast_neg, evenPart, neg_sq, sub_eq_add_neg]

/-- The two modes give a regular quotient for every choice of scale. -/
theorem two_modes (P : P256.E.Point) (c : ℂ) (hc : c ≠ 0) :
    let v := c • vector P
    v 0 + v 35 ≠ 0 ∧ (v 0 - v 35) / (v 0 + v 35) = Direct.tag 2 P := by
  have hn : evenPart (Direct.tag 2 P) ≠ 0 := even_nonzero _
  simp only [Pi.smul_apply, smul_eq_mul, zeroth, opposite]
  have he : c * ((1 + Direct.tag 2 P) * evenPart (Direct.tag 2 P)) +
      c * ((1 - Direct.tag 2 P) * evenPart (Direct.tag 2 P)) =
        2 * c * evenPart (Direct.tag 2 P) := by ring
  rw [he]
  have hd := mul_ne_zero (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) hc) hn
  exact ⟨hd, (div_eq_iff hd).mpr (by ring)⟩

def tagExpr : Expr 70 :=
  .div (.sub (.input 0) (.input 35)) (.add (.input 0) (.input 35))

theorem tag_formula :
    tagExpr.leaves = 4 ∧ tagExpr.depth = 2 ∧
      ∀ k, tagExpr.Regular (tuple k) ∧ tagExpr.eval (tuple k) = (parameter k : ℂ) := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  have h := two_modes (forward k) 1 one_ne_zero
  simp only [one_smul] at h
  exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, h.1⟩, h.2⟩

#print axioms two_modes
#print axioms tag_formula

end CompactDualSpectrum.Readout
