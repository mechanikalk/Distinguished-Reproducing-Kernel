import HilbertPolya.DeformedProjectorHardy

/-! A single finite response edge can be fitted to any prescribed point
on the critical line. The required stiffness depends on the height, so
the same edge can realize only one absolute height on that line. -/

noncomputable section
namespace HilbertPolya.OneEdgeArithmeticFit

open HilbertPolya.ResponseJet HilbertPolya.DeformedProjectorHardy

/-- On the critical line, the first endpoint equation determines the
first stiffness explicitly, independently of the rest of the profile. -/
theorem one_edge_zero_iff_stiffness (a : ℕ → ℝ) (ha : 0 < a 0)
    (z : ℂ) (hz : z.re = 1 / 2) :
    deformedResponse a (casimir z) 1 = 0 ↔ a 0 = (1 + 4 * z.im ^ 2) / 2 := by
  have hcas : casimir z = -1 - 4 * (z.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [casimir, Complex.mul_re, Complex.mul_im, hz, pow_two] <;> ring
  have hden : 2 * (a 0 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [deformedResponse_one, hcas, div_eq_zero_iff, or_iff_left hden]
  constructor
  · intro h
    have hreal := congrArg Complex.re h
    simp [← Complex.ofReal_pow] at hreal
    linarith
  · intro h
    rw [h]
    push_cast
    ring

/-- Each point on the critical line fits exactly one positive constant
stiffness at the first endpoint. This includes the real threshold. -/
theorem existsUnique_positive_one_edge_fit (z : ℂ) (hz : z.re = 1 / 2) :
    ∃! k : ℝ, 0 < k ∧ deformedResponse (fun _ ↦ k) (casimir z) 1 = 0 := by
  let k := (1 + 4 * z.im ^ 2) / 2
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k, ⟨hk, (one_edge_zero_iff_stiffness (fun _ ↦ k) hk z hz).mpr rfl⟩, ?_⟩
  intro c hc
  exact (one_edge_zero_iff_stiffness (fun _ ↦ c) hc.1 z hz).mp hc.2

/-- After fixing the first edge at one root, it selects precisely the two
signed heights with the same absolute value on the critical line. -/
theorem fixed_one_edge_zero_iff_abs_height (a : ℕ → ℝ) (ha : 0 < a 0)
    (z w : ℂ) (hz : z.re = 1 / 2) (hw : w.re = 1 / 2)
    (hroot : deformedResponse a (casimir z) 1 = 0) :
    deformedResponse a (casimir w) 1 = 0 ↔ |w.im| = |z.im| := by
  have h := (one_edge_zero_iff_stiffness a ha z hz).mp hroot
  rw [one_edge_zero_iff_stiffness a ha w hw, ← sq_eq_sq_iff_abs_eq_abs]
  constructor <;> intro he <;> linarith

end HilbertPolya.OneEdgeArithmeticFit
