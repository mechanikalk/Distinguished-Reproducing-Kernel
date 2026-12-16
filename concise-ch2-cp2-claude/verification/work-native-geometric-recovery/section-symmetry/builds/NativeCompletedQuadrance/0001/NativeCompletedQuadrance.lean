import NativeCompletedQuadranceProjection

/-! Quadrance and point-line spread are the normalized retained and discarded
squared lengths. Ratios of inner products and the Gram formula are consequences.
No sign constraint is imposed on the real-valued signed readouts. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra

def quadrance (face : Bool) (x p : Homogeneous) : Scalar :=
  signedHermitian face (projected face x p) (projected face x p) / signedHermitian face x x

def pointLineSpread (face : Bool) (x p : Homogeneous) : Scalar :=
  signedHermitian face (discarded face x p) (discarded face x p) / signedHermitian face x x

def gramDet2 (face : Bool) (x p : Homogeneous) : Scalar :=
  signedHermitian face x x * signedHermitian face p p -
    signedHermitian face x p * signedHermitian face p x

def pairEta (face : Bool) (x p : Homogeneous) : Scalar :=
  normSq (signedHermitian face x p) / (signedHermitian face x x * signedHermitian face p p)

theorem projection_and_residual_norm (face : Bool) (x p : Homogeneous)
    (hp : signedHermitian face p p ≠ 0) :
    signedHermitian face (projected face x p) p = 0 ∧
    signedHermitian face (projected face x p) (projected face x p) =
      gramDet2 face x p / signedHermitian face p p ∧
    signedHermitian face x (projected face x p) =
      signedHermitian face (projected face x p) (projected face x p) := by
  refine ⟨projection_incident face x p hp,?_,mixed_projection_norm face x p hp⟩
  rw [projected_norm face x p hp,gramDet2,pair_product,div_mul,div_mul]
  have hc := cancel _ hp
  grind only

theorem quadrance_gram_formula (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) :
    quadrance face x p = gramDet2 face x p /
      (signedHermitian face x x * signedHermitian face p p) := by
  rw [quadrance,(projection_and_residual_norm face x p hd.2).2.1]
  simp only [div_mul,inv_mul]
  grind only

theorem pointLineSpread_eq_pairEta (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) :
    pointLineSpread face x p = pairEta face x p := by
  rw [pointLineSpread,discarded_norm face x p hd.2,pairEta]
  simp only [div_mul,inv_mul]
  grind only

theorem quadrance_eq_one_sub_pairEta (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) : quadrance face x p = 1 - pairEta face x p := by
  rw [quadrance_gram_formula face x p hd,gramDet2,pair_product,pairEta,div_mul,div_mul]
  have hc := cancel _ (mul_ne_zero hd.1 hd.2)
  grind only

theorem quadrance_add_spread (face : Bool) (x p : Homogeneous) (hd : PairDomain face x p) :
    quadrance face x p + pointLineSpread face x p = 1 := by
  rw [quadrance_eq_one_sub_pairEta face x p hd,pointLineSpread_eq_pairEta face x p hd]
  grind only

theorem normSq_zero_iff (a : Scalar) : normSq a = 0 ↔ a = 0 := by
  rw [normSq,mul_eq_zero_iff]
  exact ⟨fun h => h.elim id (fun hs => (star_involutive a).symm.trans
    ((congrArg star hs).trans star_zero)),Or.inl⟩

theorem quotient_zero_iff (a b : Scalar) (hb : b≠0) : a/b=0 ↔ a=0 := by
  rw [div_mul]
  have hc := cancel _ hb
  constructor <;> intro h <;> grind only

theorem pointLineSpread_zero_iff (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) :
    pointLineSpread face x p = 0 ↔ signedHermitian face x p = 0 := by
  rw [pointLineSpread_eq_pairEta face x p hd,pairEta,
    quotient_zero_iff _ _ (mul_ne_zero hd.1 hd.2),normSq_zero_iff]

theorem quadrance_zero_iff (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) :
    quadrance face x p = 0 ↔ gramDet2 face x p = 0 := by
  rw [quadrance_gram_formula face x p hd,quotient_zero_iff _ _ (mul_ne_zero hd.1 hd.2)]

theorem readouts_star (face : Bool) (x p : Homogeneous) :
    star (quadrance face x p) = quadrance face x p ∧
    star (pointLineSpread face x p) = pointLineSpread face x p := by
  unfold quadrance pointLineSpread
  rw [star_div,star_div,diagonal_star,diagonal_star,diagonal_star]
  exact ⟨rfl,rfl⟩

theorem pairEta_projection (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p)
    (hy : signedHermitian face (projected face x p) (projected face x p) ≠ 0) :
    pairEta face x (projected face x p) = quadrance face x p := by
  rw [pairEta,mixed_projection_norm face x p hd.2,normSq,diagonal_star,quadrance,
    div_mul,div_mul,inv_mul]
  have hc := cancel _ hy
  grind only

theorem projection_quadrance_identity (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p)
    (hy : signedHermitian face (projected face x p) (projected face x p) ≠ 0) :
    pairEta face x (projected face x p) = 1 - pairEta face x p ∧
    quadrance face x (projected face x p) = pointLineSpread face x p := by
  rw [quadrance_eq_one_sub_pairEta face x (projected face x p) ⟨hd.1,hy⟩,
    pairEta_projection face x p hd hy,quadrance_eq_one_sub_pairEta face x p hd,
    pointLineSpread_eq_pairEta face x p hd]
  exact ⟨rfl,by grind only⟩

theorem pairDomain_rescaling (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    PairDomain face (scale a x) (scale b p) := by
  unfold PairDomain
  rw [signedHermitian_smul,signedHermitian_smul]
  exact ⟨mul_ne_zero (mul_ne_zero ha (star_ne_zero ha)) hd.1,
    mul_ne_zero (mul_ne_zero hb (star_ne_zero hb)) hd.2⟩

theorem cancel_quotient (a b c : Scalar) (hc : c≠0) : (c*a)/(c*b)=a/b := by
  rw [div_mul,div_mul,inv_mul]
  have he := cancel _ hc
  grind only

theorem pairEta_rescaling (face : Bool) (x p : Homogeneous)
    (_hd : PairDomain face x p) (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    pairEta face (scale a x) (scale b p) = pairEta face x p := by
  unfold pairEta
  rw [signedHermitian_smul,signedHermitian_smul,signedHermitian_smul]
  have hs := mul_ne_zero (mul_ne_zero ha (star_ne_zero ha)) (mul_ne_zero hb (star_ne_zero hb))
  rw [← cancel_quotient (normSq (signedHermitian face x p)) _ _ hs]
  apply congrArg₂ (fun u v : Scalar => u/v)
  · simp only [normSq,star_mul,star_involutive]
    grind only
  · grind only

theorem readouts_rescaling (face : Bool) (x p : Homogeneous)
    (hd : PairDomain face x p) (a b : Scalar) (ha : a ≠ 0) (hb : b ≠ 0) :
    quadrance face (scale a x) (scale b p) = quadrance face x p ∧
    pointLineSpread face (scale a x) (scale b p) = pointLineSpread face x p := by
  have hs := pairDomain_rescaling face x p hd a b ha hb
  rw [quadrance_eq_one_sub_pairEta _ _ _ hs,quadrance_eq_one_sub_pairEta _ _ _ hd,
    pointLineSpread_eq_pairEta _ _ _ hs,pointLineSpread_eq_pairEta _ _ _ hd,
    pairEta_rescaling _ _ _ hd a b ha hb]
  exact ⟨rfl,rfl⟩

end Concise.NativeCompletedQuadrance
