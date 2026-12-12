import NativeCompletedQuadranceAffine

/-! The typed charts supply both nonnull diagonals. The open noncompact
chart also excludes every mixed pole. These are proved by rational bounds
on representatives of the completed scalars. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeCompletedQuadrance
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pairing)
open NativeSelection (Chart vector BelowOne)
open NativeCauchyScalars (Sequence sequenceConstant sequenceAdd sequenceMul sequenceStar
  ofSequence ofSequence_eq_iff)
open NativeGaussianRational (norm)

theorem separated (f g : Sequence) (a b : Rat) (hab : a < b)
    (hf : ∃ N : Nat, ∀ n, N ≤ n → (f.values n).re ≤ a)
    (hg : ∀ n, b ≤ (g.values n).re) :
    ofSequence f ≠ ofSequence g := by
  intro he
  have hd : 0 < b-a := by grind only
  obtain ⟨M,hM⟩ := (ofSequence_eq_iff f g).mp he ((b-a)*(b-a)) (Rat.mul_pos hd hd)
  obtain ⟨N,hN⟩ := hf
  let k := max M N
  have hm := hM k (Nat.le_max_left _ _)
  have hn := hN k (Nat.le_max_right _ _)
  have hl := hg k
  let t := (g.values k).re - (f.values k).re
  have hs : b-a ≤ t := by unfold t; grind only
  have hp := Rat.mul_nonneg (show 0 ≤ t-(b-a) by grind only)
    (show 0 ≤ t+(b-a) by grind only)
  have hi := NativeGaussianRational.square_nonneg ((f.values k - g.values k).im)
  have hr : (f.values k - g.values k).re= -t := by
    change (f.values k).re + -(g.values k).re= -t
    unfold t
    grind only
  unfold norm at hm
  rw [hr] at hm
  grind only

def normSequence (a b : Sequence) : Sequence :=
  sequenceAdd (sequenceMul (sequenceStar a) a) (sequenceMul (sequenceStar b) b)

theorem normSequence_nonneg (a b : Sequence) (n : Nat) :
    0 ≤ ((normSequence a b).values n).re := by
  have ha : NativeGaussianRational.star (a.values n)*a.values n=
      NativeGaussianRational.ofRat (norm (a.values n)) := NativeGaussianRational.star_mul_self _
  have hb : NativeGaussianRational.star (b.values n)*b.values n=
      NativeGaussianRational.ofRat (norm (b.values n)) := NativeGaussianRational.star_mul_self _
  change 0 ≤ (NativeGaussianRational.star (a.values n)*a.values n+
    NativeGaussianRational.star (b.values n)*b.values n).re
  rw [ha,hb]
  change 0 ≤ norm (a.values n) + norm (b.values n)
  have h₁ := NativeGaussianRational.norm_nonneg (a.values n)
  have h₂ := NativeGaussianRational.norm_nonneg (b.values n)
  grind only

theorem nonnegative_length (x : Point) :
    ∃ f : Sequence, ofSequence f = pairing x x ∧ ∀ n, 0 ≤ (f.values n).re := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x.1
  obtain ⟨b,hb⟩ := Quotient.exists_rep x.2
  refine ⟨normSequence a b,?_,normSequence_nonneg a b⟩
  unfold pairing
  rw [← ha,← hb]
  rfl

theorem compact_nonnull (x : Point) : signedDenominator true x x ≠ 0 := by
  obtain ⟨f,hf,h⟩ := nonnegative_length x
  have hs := separated (sequenceConstant 0) (sequenceAdd (sequenceConstant 1) f) 0 1
    (by decide) ⟨0,fun n _ => Rat.le_refl⟩ (by
      intro n
      change (1 : Rat) ≤ 1+(f.values n).re
      have := h n
      grind only)
  change (0 : Scalar) ≠ 1+ofSequence f at hs
  rw [hf] at hs
  change 1+1*pairing x x ≠ 0
  grind only

theorem below_sum_exclusion {u v : Scalar} (hu : BelowOne u) (hv : BelowOne v)
    (x : Point) : u+v ≠ (1+1)+pairing x x := by
  obtain ⟨f,rfl,a,ha,M,hM⟩ := hu
  obtain ⟨g,rfl,b,hb,N,hN⟩ := hv
  obtain ⟨q,hq,h⟩ := nonnegative_length x
  rw [← hq]
  apply separated (sequenceAdd f g)
    (sequenceAdd (sequenceAdd (sequenceConstant 1) (sequenceConstant 1)) q)
    (a+b) (1+1) (by grind only)
  · refine ⟨max M N,fun n hn => ?_⟩
    change (f.values n).re+(g.values n).re ≤ a+b
    have hm := hM n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hl := hN n (Nat.le_trans (Nat.le_max_right _ _) hn)
    grind only
  · intro n
    change (1 : Rat)+1 ≤ (1+1)+(q.values n).re
    have := h n
    grind only

theorem chart_bound {x : Point} (hx : Chart false (vector x)) : BelowOne (pairing x x) := by
  rcases hx with h | h
  · contradiction
  · rw [NativeSelection.overlap_pairing,NativeSelection.point_vector] at h
    exact h

theorem noncompact_nonpolar {x y : Point}
    (hx : Chart false (vector x)) (hy : Chart false (vector y)) :
    signedDenominator false x y ≠ 0 := by
  intro he
  change 1+(-1)*pairing y x=0 at he
  have h₁ : pairing y x=1 := by grind only
  have h₂ : pairing x y=1 := by
    rw [← NativeCompletedPointGeometry.pairing_hermitian,h₁,NativeCauchyScalars.star_one]
  apply below_sum_exclusion (chart_bound hx) (chart_bound hy) (x.1-y.1,x.2-y.2)
  simp only [pairing,star_sub] at h₁ h₂ ⊢
  grind only

theorem chart_nonnull {face : Bool} {x : Point} (hx : Chart face (vector x)) :
    signedHermitian face (affineLift x) (affineLift x) ≠ 0 := by
  rw [affine_pairing]
  cases face
  · exact noncompact_nonpolar hx hx
  · exact compact_nonnull x

theorem chart_domain {face : Bool} {x p : Point}
    (hx : Chart face (vector x)) (hp : Chart face (vector p)) :
    PairDomain face (affineLift x) (affineLift p) :=
  ⟨chart_nonnull hx,chart_nonnull hp⟩

theorem chart_readouts {I : Type} (f : NativeJointSigned.Family I)
    (hf : NativeJointSigned.Specified I f) {face : Bool} {x p : Point}
    (hx : Chart face (vector x)) (hp : Chart face (vector p)) :
    readQuadrance f.1 face (affineLift x) (affineLift p) =
      quadrance face (affineLift x) (affineLift p) ∧
    readSpread f.1 face (affineLift x) (affineLift p) =
      pointLineSpread face (affineLift x) (affineLift p) :=
  readouts_from_kernel f hf _ _ _ (chart_domain hx hp)

/-- The homogeneous compact form is anisotropic in three coordinates.
The noncompact boundary has null vectors, so this is sign-specific. -/
theorem compact_anisotropy (x : Homogeneous) :
    signedHermitian true x x=0 ↔ x=(0,0,0) := by
  constructor
  · intro h
    by_cases h₀ : x.1=0
    · have he : star x.2.1*x.2.1 + star x.2.2*x.2.2 = 0 := by
        change x.1*star x.1+1*(x.2.1*star x.2.1+x.2.2*star x.2.2)=0 at h
        grind only
      have hz := NativeCauchyScalarPositive.anisotropy x.2.1 x.2.2 he
      exact Prod.ext h₀ (Prod.ext hz.1 hz.2)
    · let y : Point := (x.1⁻¹*x.2.1,x.1⁻¹*x.2.2)
      have hs : scale x.1⁻¹ x = affineLift y :=
        Prod.ext (NativeCauchyScalarInverse.inverse_mul_cancel _ h₀) rfl
      have hn := compact_nonnull y
      rw [← affine_pairing,← hs,signedHermitian_smul,h] at hn
      exact False.elim (hn (by grind only))
  · intro he
    subst x
    simp only [signedHermitian]
    grind only

theorem noncompact_boundary :
    signedHermitian false (1,1,0) (1,1,0) = 0 := by
  change 1*star 1+(-1)*(1*star 1+0*star 0) = 0
  rw [star_one]
  grind only

end Concise.NativeCompletedQuadrance
