import NativeHyperbolicGramAlgebra

/-! The exact native kernel's null Gram vectors are precisely its zero response
presentations on the ball. Cauchy--Schwarz is derived from the proved PSD theorem
by explicit finite perturbations, without adding a model or positivity premise. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicGramRadical
open NativeGaussianRational (Scalar ofRat norm)
open NativeGaussianScalarAlgebra (star star_zero star_one star_add star_mul star_neg star_involutive)
open NativeDatumPointGeometry (Point)
open NativeDatumKernelDomain (Ball)
open NativeHyperbolicGramAlgebra

theorem ofRat_neg (a : Rat) : ofRat (-a) = -ofRat a := NativeGaussianRational.ofRat_neg a

theorem ofRat_sub (a b : Rat) : ofRat (a-b) = ofRat a-ofRat b := by
  rw [Rat.sub_eq_add_neg,NativeGaussianRational.ofRat_add,NativeGaussianRational.ofRat_neg]
  rfl

theorem gram_scaled_append (s t : Scalar) (a b : List Row) :
    gram (scaleRows s a++scaleRows t b) (scaleRows s a++scaleRows t b) =
      star s*s*gram a a + star s*t*gram a b + star t*s*gram b a + star t*t*gram b b := by
  simp only [gram_append_left,gram_append_right,gram_scale_left,gram_scale_right]
  grind

theorem null_orthogonal (a b : List Row) (ha : BallRows a) (hb : BallRows b)
    (hzero : gram a a = 0) : gram a b = 0 := by
  obtain ⟨d,hd,hbb⟩ := gram_positive b hb
  by_cases hc : gram a b = 0
  · exact hc
  · let c := gram a b
    have hn : norm c ≠ 0 := NativeGaussianRational.norm_ne_zero hc
    let q : Rat := (d+1)/norm c
    let s : Scalar := ofRat (-q)*c
    have hball := ballRows_append _ _ (ballRows_scale s a ha) (ballRows_scale 1 b hb)
    have hp := gram_nonnegative (scaleRows s a++scaleRows 1 b) hball
    have hba : gram b a = star c := (gram_hermitian a b).symm
    have hnorm : star c*c = ofRat (norm c) := NativeGaussianRational.star_mul_self c
    have hcalc : gram (scaleRows s a++scaleRows 1 b) (scaleRows s a++scaleRows 1 b) =
        ofRat (d-2*q*norm c) := by
      rw [gram_scaled_append,hzero,hbb,hba]
      change star s*s*0 + star s*1*c + star 1*s*star c + star 1*1*ofRat d = _
      simp only [s,star_mul,NativeGaussianRational.star_ofRat,star_one]
      simp only [ofRat_sub,NativeGaussianRational.ofRat_mul,ofRat_neg]
      have htwo : ofRat (2 : Rat) = (2 : Scalar) := rfl
      rw [htwo]
      grind
    rw [hcalc] at hp
    change 0 ≤ d-2*q*norm c at hp
    have hq : q*norm c = d+1 := by dsimp [q]; grind
    have hf : False := by grind
    exact hf.elim

theorem gram_of_response_zero (a b : List Row) (ha : BallRows a)
    (hz : ∀ z, Ball z → response b z = 0) : gram a b = 0 := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    have hparts := (ballRows_cons r a).mp ha
    rw [gram_cons_left,hz r.2 hparts.1,ih hparts.2]
    grind

theorem self_zero_iff_response_zero (rows : List Row) (hrows : BallRows rows) :
    gram rows rows = 0 ↔ ∀ z, Ball z → response rows z = 0 := by
  constructor
  · intro h z hz
    have hg := null_orthogonal rows [(1,z)] hrows (ballRows_singleton z hz 1) h
    rw [gram_singleton_right] at hg
    have hs : star (response rows z) = 0 := by grind
    have hss := congrArg star hs
    simpa only [star_involutive,star_zero] using hss
  · exact gram_of_response_zero rows rows hrows

theorem cauchy_schwarz (a b : List Row) (ha : BallRows a) (hb : BallRows b) :
    norm (gram a b) ≤ (gram a a).re * (gram b b).re := by
  obtain ⟨ar,har,haa⟩ := gram_positive a ha
  obtain ⟨br,hbr,hbb⟩ := gram_positive b hb
  by_cases hz : ar = 0
  · have haz : gram a a = 0 := by rw [haa,hz]; rfl
    rw [null_orthogonal a b ha hb haz,haa,hbb,hz]
    rw [NativeHyperbolicRemainderBounds.norm_zero]
    change (0 : Rat) ≤ 0*br
    grind
  · have hap : 0 < ar := by grind
    let c := gram a b
    have hba : gram b a = star c := (gram_hermitian a b).symm
    have hnorm : star c*c = ofRat (norm c) := NativeGaussianRational.star_mul_self c
    have hball := ballRows_append _ _ (ballRows_scale (-c) a ha) (ballRows_scale (ofRat ar) b hb)
    have hp := gram_nonnegative (scaleRows (-c) a++scaleRows (ofRat ar) b) hball
    have hcalc : gram (scaleRows (-c) a++scaleRows (ofRat ar) b)
        (scaleRows (-c) a++scaleRows (ofRat ar) b) = ofRat (ar*(ar*br-norm c)) := by
      rw [gram_scaled_append,haa,hbb,hba]
      change star (-c)*(-c)*ofRat ar + star (-c)*ofRat ar*c +
        star (ofRat ar)*(-c)*star c + star (ofRat ar)*ofRat ar*ofRat br = _
      simp only [star_neg,NativeGaussianRational.star_ofRat,NativeGaussianRational.ofRat_mul,ofRat_sub]
      grind
    rw [hcalc] at hp
    change 0 ≤ ar*(ar*br-norm c) at hp
    rw [haa,hbb]
    change norm c ≤ ar*br
    have hi : 0 < ar⁻¹ := Rat.inv_pos.mpr hap
    have hmul := Rat.mul_nonneg (Rat.le_of_lt hi) hp
    have hcancel := Rat.inv_mul_cancel ar hz
    rw [← Rat.mul_assoc,hcancel,Rat.one_mul] at hmul
    exact (Rat.le_iff_sub_nonneg _ _).mpr hmul

end Concise.NativeHyperbolicGramRadical
