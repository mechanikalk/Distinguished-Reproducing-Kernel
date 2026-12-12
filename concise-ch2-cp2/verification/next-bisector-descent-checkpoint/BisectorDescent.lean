import Concise.QuadranceSpread
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
The actual signed bisector zero locus, including isotropic test points.
Target: CDI:signed-polarity-and-bisectors:proposition:projective-descent-of-bisectors
(main.tex 3995–3998), using the definition at 3945–3964.
The signed form is diag(1,ε,ε), linear in the first slot. The source's
nonnull focus domain is explicit; no test-point self-pairing or off-diagonal
pairing is required. Complex field/projectivization foundations are inherited;
no internal ProofMember certification is asserted.
-/

noncomputable section
namespace Concise.BisectorDescentDraft
open HermitianCycles

abbrev Ray := Projectivization ℂ Homogeneous

def FocusDomain (compact : Bool) (a b : Homogeneous) : Prop :=
  signedHermitian compact a a * signedHermitian compact b b ≠ 0

/-- The literal polynomial from CDI3945–3964, with real norm squares cast to ℂ. -/
def polynomial (compact : Bool) (a b x : Homogeneous) : ℂ :=
  (Complex.normSq (signedHermitian compact x a) : ℂ) * signedHermitian compact b b -
    (Complex.normSq (signedHermitian compact x b) : ℂ) * signedHermitian compact a a

theorem normSq_pairing_smul (compact : Bool) (u v : ℂ) (x y : Homogeneous) :
    Complex.normSq (signedHermitian compact (u • x) (v • y)) =
      Complex.normSq u * Complex.normSq v *
        Complex.normSq (signedHermitian compact x y) := by
  rw [signedHermitian_smul]
  simp only [Complex.normSq_mul, Complex.normSq_conj, RCLike.star_def]

theorem diagonal_smul (compact : Bool) (u : ℂ) (x : Homogeneous) :
    signedHermitian compact (u • x) (u • x) =
      (Complex.normSq u : ℂ) * signedHermitian compact x x := by
  rw [signedHermitian_smul]
  change u * (starRingEnd ℂ) u * _ = _
  rw [Complex.mul_conj]

/-- Both terms acquire exactly the same real factor, on both signed faces. -/
theorem polynomial_rescaling (compact : Bool) (a b x : Homogeneous) (u v w : ℂ) :
    polynomial compact (u • a) (v • b) (w • x) =
      ((Complex.normSq w * Complex.normSq u * Complex.normSq v : ℝ) : ℂ) *
        polynomial compact a b x := by
  simp only [polynomial, normSq_pairing_smul, diagonal_smul, Complex.ofReal_mul]
  ring

theorem scale_factor_pos (u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    0 < Complex.normSq w * Complex.normSq u * Complex.normSq v := by
  exact mul_pos (mul_pos (Complex.normSq_pos.mpr hw) (Complex.normSq_pos.mpr hu))
    (Complex.normSq_pos.mpr hv)

theorem polynomial_zero_rescaling (compact : Bool) (a b x : Homogeneous)
    (u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    polynomial compact (u • a) (v • b) (w • x) = 0 ↔
      polynomial compact a b x = 0 := by
  rw [polynomial_rescaling]
  have hscale : ((Complex.normSq w * Complex.normSq u * Complex.normSq v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (scale_factor_pos u v w hu hv hw))
  exact mul_eq_zero_iff_left hscale

theorem focusDomain_rescaling (compact : Bool) (a b : Homogeneous)
    (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    FocusDomain compact (u • a) (v • b) ↔ FocusDomain compact a b := by
  simp only [FocusDomain, signedHermitian_smul, mul_ne_zero_iff, star_ne_zero]
  tauto

/-- Equality of all three actual projective classes preserves the zero equation. -/
theorem zero_iff_of_projective_eq (compact : Bool) (a b x a' b' x' : Homogeneous)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hx' : x' ≠ 0)
    (hA : Projectivization.mk ℂ a' ha' = Projectivization.mk ℂ a ha)
    (hB : Projectivization.mk ℂ b' hb' = Projectivization.mk ℂ b hb)
    (hX : Projectivization.mk ℂ x' hx' = Projectivization.mk ℂ x hx) :
    polynomial compact a' b' x' = 0 ↔ polynomial compact a b x = 0 := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ a' a ha' ha).mp hA
  obtain ⟨v, hv⟩ := (Projectivization.mk_eq_mk_iff ℂ b' b hb' hb).mp hB
  obtain ⟨w, hw⟩ := (Projectivization.mk_eq_mk_iff ℂ x' x hx' hx).mp hX
  rw [← hu, ← hv, ← hw]
  exact polynomial_zero_rescaling compact a b x u v w u.ne_zero v.ne_zero w.ne_zero

/-- The source zero locus as an actual set of rays, for given focus vectors. -/
def zeroLocus (compact : Bool) (a b : Homogeneous) : Set Ray :=
  {X | ∃ (x : Homogeneous) (hx : x ≠ 0),
    Projectivization.mk ℂ x hx = X ∧ polynomial compact a b x = 0}

theorem mem_zeroLocus_mk (compact : Bool) (a b x : Homogeneous)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ zeroLocus compact a b ↔
      polynomial compact a b x = 0 := by
  constructor
  · rintro ⟨y, hy, he, hz⟩
    exact (zero_iff_of_projective_eq compact a b x a b y
      ha hb hx ha hb hy rfl rfl he).mp hz
  · intro hz
    exact ⟨x, hx, rfl, hz⟩

theorem zeroLocus_eq_of_projective_eq (compact : Bool) (a b a' b' : Homogeneous)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hA : Projectivization.mk ℂ a' ha' = Projectivization.mk ℂ a ha)
    (hB : Projectivization.mk ℂ b' hb' = Projectivization.mk ℂ b hb) :
    zeroLocus compact a' b' = zeroLocus compact a b := by
  ext X
  induction X using Projectivization.ind with
  | h x hx =>
    rw [mem_zeroLocus_mk compact a' b' x ha' hb' hx,
      mem_zeroLocus_mk compact a b x ha hb hx]
    exact zero_iff_of_projective_eq compact a b x a' b' x
      ha hb hx ha' hb' hx hA hB rfl

/-- An actual projective zero locus taking the two focus rays as its data. -/
def bisector (compact : Bool) (A B : Ray) : Set Ray :=
  zeroLocus compact A.rep B.rep

theorem bisector_mk (compact : Bool) (a b : Homogeneous) (ha : a ≠ 0) (hb : b ≠ 0) :
    bisector compact (Projectivization.mk ℂ a ha) (Projectivization.mk ℂ b hb) =
      zeroLocus compact a b := by
  exact zeroLocus_eq_of_projective_eq compact a b _ _ ha hb
    (Projectivization.rep_nonzero _) (Projectivization.rep_nonzero _)
    (Projectivization.mk_rep _) (Projectivization.mk_rep _)

/-- Whole CDI3995–3998: the literal polynomial is represented by a set whose
arguments are the three projective classes. The original focus domain is
retained, with no nonnull or nonorthogonality assumption on the test point. -/
theorem projective_descent (compact : Bool) (a b x : Homogeneous)
    (_hfoci : FocusDomain compact a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    bisector compact (Projectivization.mk ℂ a ha) (Projectivization.mk ℂ b hb) =
      zeroLocus compact a b ∧
    (Projectivization.mk ℂ x hx ∈
      bisector compact (Projectivization.mk ℂ a ha) (Projectivization.mk ℂ b hb) ↔
      polynomial compact a b x = 0) := by
  refine ⟨bisector_mk compact a b ha hb, ?_⟩
  rw [bisector_mk]
  exact mem_zeroLocus_mk compact a b x ha hb hx

end Concise.BisectorDescentDraft
