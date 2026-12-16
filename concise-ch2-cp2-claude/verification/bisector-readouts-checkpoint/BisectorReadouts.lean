import Concise.BisectorDescent

/-! Further signed-bisector consequences in the existing scalar model.
The equal-modulus statement retains the source's nonnull test-vector domain.
This separate draft is not part of the current 106-source checkpoint. -/
noncomputable section
namespace Concise.BisectorReadoutsDraft
open HermitianCycles BisectorDescent

theorem polynomial_zero_iff_pairEta (compact : Bool) (a b x : Homogeneous)
    (hf : FocusDomain compact a b) (hx : signedHermitian compact x x ≠ 0) :
    polynomial compact a b x = 0 ↔
      GramTriangle.pairEta compact x a = GramTriangle.pairEta compact x b := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hf
  unfold polynomial GramTriangle.pairEta
  rw [div_eq_div_iff (mul_ne_zero hx ha) (mul_ne_zero hx hb), sub_eq_zero]
  constructor
  · intro h
    calc
      (Complex.normSq (signedHermitian compact x a) : ℂ) *
          (signedHermitian compact x x * signedHermitian compact b b) =
        signedHermitian compact x x *
          ((Complex.normSq (signedHermitian compact x a) : ℂ) * signedHermitian compact b b) := by ring
      _ = signedHermitian compact x x *
          ((Complex.normSq (signedHermitian compact x b) : ℂ) * signedHermitian compact a a) := by rw [h]
      _ = _ := by ring
  · intro h
    apply mul_left_cancel₀ hx
    calc
      signedHermitian compact x x *
          ((Complex.normSq (signedHermitian compact x a) : ℂ) * signedHermitian compact b b) =
        (Complex.normSq (signedHermitian compact x a) : ℂ) *
          (signedHermitian compact x x * signedHermitian compact b b) := by ring
      _ = (Complex.normSq (signedHermitian compact x b) : ℂ) *
          (signedHermitian compact x x * signedHermitian compact a a) := h
      _ = _ := by ring

theorem polynomial_zero_iff_quadrance (compact : Bool) (a b x : Homogeneous)
    (hf : FocusDomain compact a b) (hx : signedHermitian compact x x ≠ 0) :
    polynomial compact a b x = 0 ↔
      QuadranceSpread.quadrance compact x a = QuadranceSpread.quadrance compact x b := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hf
  rw [polynomial_zero_iff_pairEta compact a b x hf hx,
    QuadranceSpread.quadrance_eq_one_sub_pairEta compact x a ⟨hx, ha⟩,
    QuadranceSpread.quadrance_eq_one_sub_pairEta compact x b ⟨hx, hb⟩]
  exact sub_right_inj.symm

theorem polynomial_zero_iff_pointLineSpread (compact : Bool) (a b x : Homogeneous)
    (hf : FocusDomain compact a b) (hx : signedHermitian compact x x ≠ 0) :
    polynomial compact a b x = 0 ↔
      QuadranceSpread.pointLineSpread compact x a = QuadranceSpread.pointLineSpread compact x b := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hf
  rw [QuadranceSpread.pointLineSpread_eq_pairEta compact x a ⟨hx, ha⟩,
    QuadranceSpread.pointLineSpread_eq_pairEta compact x b ⟨hx, hb⟩]
  exact polynomial_zero_iff_pairEta compact a b x hf hx

theorem mem_bisector_iff_pairEta (compact : Bool) (a b x : Homogeneous)
    (hf : FocusDomain compact a b) (hx : signedHermitian compact x x ≠ 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hx0 : x ≠ 0) :
    Projectivization.mk ℂ x hx0 ∈
      bisector compact (Projectivization.mk ℂ a ha0) (Projectivization.mk ℂ b hb0) ↔
        GramTriangle.pairEta compact x a = GramTriangle.pairEta compact x b := by
  rw [(projective_descent compact a b x hf ha0 hb0 hx0).2]
  exact polynomial_zero_iff_pairEta compact a b x hf hx

def rayMap (g : Homogeneous ≃ₗ[ℂ] Homogeneous) : Ray → Ray :=
  Projectivization.map g.toLinearMap g.injective

theorem rayMap_mk (g : Homogeneous ≃ₗ[ℂ] Homogeneous) (x : Homogeneous) (hx : x ≠ 0) :
    rayMap g (Projectivization.mk ℂ x hx) =
      Projectivization.mk ℂ (g x) (by simpa using g.injective.ne hx) := rfl

theorem polynomial_unitary (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (a b x : Homogeneous) :
    polynomial compact (g a) (g b) (g x) = polynomial compact a b x := by
  simp only [polynomial, hg]

theorem zeroLocus_unitary_image (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (a b : Homogeneous) :
    rayMap g '' zeroLocus compact a b = zeroLocus compact (g a) (g b) := by
  ext X
  constructor
  · rintro ⟨Y, ⟨y, hy, hyY, hpoly⟩, rfl⟩
    refine ⟨g y, by simpa using g.injective.ne hy, ?_, ?_⟩
    · rw [← hyY, rayMap_mk]
    · exact (polynomial_unitary compact g hg a b y).trans hpoly
  · rintro ⟨x, hx, hxX, hpoly⟩
    have hy : g.symm x ≠ 0 := by simpa using g.symm.injective.ne hx
    refine ⟨Projectivization.mk ℂ (g.symm x) hy, ?_, ?_⟩
    · refine ⟨g.symm x, hy, rfl, ?_⟩
      have he := polynomial_unitary compact g hg a b (g.symm x)
      rw [g.apply_symm_apply] at he
      exact he.symm.trans hpoly
    · rw [rayMap_mk]
      simpa only [g.apply_symm_apply] using hxX

/-- Actual projective-set covariance, not merely the polynomial identity.
The map is a complex-linear equivalence preserving the given signed pairing. -/
theorem bisector_unitary_image (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (A B : Ray) :
    rayMap g '' bisector compact A B = bisector compact (rayMap g A) (rayMap g B) := by
  induction A using Projectivization.ind with
  | h a ha =>
    induction B using Projectivization.ind with
    | h b hb =>
      rw [bisector_mk, rayMap_mk, rayMap_mk, bisector_mk]
      exact zeroLocus_unitary_image compact g hg a b

end Concise.BisectorReadoutsDraft
