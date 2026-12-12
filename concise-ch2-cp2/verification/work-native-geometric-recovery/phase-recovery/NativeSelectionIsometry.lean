import NativeSelectionAdmission

/-! Four evaluations of the same admitted return determine the overlap.
Small simultaneous probes keep all hypotheses on the actual chart. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (sequenceMul sequenceConstant)
open NativeGaussianRational (ofRat)
variable {face : Bool}

theorem chart_neg {m : Nat} {x : Vec m} (hx : Chart face x) :
    Chart face (smul (-1) x) := by
  unfold Chart
  rw [overlap_scale,star_neg,star_one,show -1*(-1 : Scalar)*overlap x x=overlap x x by grind]
  exact hx

theorem chart_half {m : Nat} {x : Vec m} (hx : Chart face x) :
    Chart face (smul (rat (1/2)) x) := by
  rcases hx with h | ⟨f,hf,b,hb,N,hN⟩
  · exact Or.inl h
  right
  rw [overlap_scale,rat_star,← rat_mul,← hf]
  refine ⟨sequenceMul (sequenceConstant (ofRat ((1/2)*(1/2)))) f,rfl,b/4,by grind,N,fun n hn => ?_⟩
  change 1/2*(1/2)*(f.values n).re-0*(f.values n).im ≤ b/4
  have h := hN n hn
  grind only

theorem profile_cubic (a b : Scalar) (h : profile face 3 a=profile face 3 b)
    (hn : profile face 3 (-a)=profile face 3 (-b)) :
    6*a+2*a^3=6*b+2*b^3 := by
  cases face with
  | true =>
    change (1+a)^3=(1+b)^3 at h
    change (1+ -a)^3=(1+ -b)^3 at hn
    grind
  | false =>
    have refl (x : Scalar) : NativeCauchyScalarInverse.inverse
        (profile false 3 x)=(1-x)^3 := NativeCauchyScalarInverse.inverse_inverse _
    have h1 := congrArg NativeCauchyScalarInverse.inverse h
    have h2 := congrArg NativeCauchyScalarInverse.inverse hn
    rw [refl,refl] at h1 h2
    grind

theorem returned_odd {u v : Vec 2} (hr : Returns face u v)
    (x y : Vec 2) (hx : Chart face x) (hy : Chart face y) :
    let a := overlap (generator u v x) (generator u v y)
    let b := overlap x y
    6*a+2*a^3=6*b+2*b^3 := by
  apply profile_cubic (face := face) _ _ (hr _ _ hx hy)
  have h := hr _ _ (chart_neg hx) hy
  unfold kernel at h
  rw [generator_smul,overlap_smul_left,overlap_smul_left] at h
  have neg (a : Scalar) : -1*a= -a := by grind
  rw [neg,neg] at h
  exact h

theorem chart_isometry {u v : Vec 2} (hr : Returns face u v)
    (x y : Vec 2) (hx : Chart face x) (hy : Chart face y) :
    overlap (generator u v x) (generator u v y)=overlap x y := by
  have h := returned_odd hr x y hx hy
  have hh := returned_odd hr _ y (chart_half hx) hy
  dsimp only at h hh
  rw [generator_smul,overlap_smul_left,overlap_smul_left] at hh
  have ht : rat (1/2)+rat (1/2)=1 := by
    rw [← rat_add,show (1/2+1/2 : Rat)=1 by grind,rat_one]
  grind only

/-- The arbitrary vectors need not themselves lie in the hyperbolic chart. -/
theorem global_isometry {u v : Vec 2} (hr : Returns face u v) (x y : Vec 2) :
    overlap (generator u v x) (generator u v y)=overlap x y := by
  obtain ⟨q,hq,hx,hy⟩ := small_pair face x y
  have h := chart_isometry hr _ _ hx hy
  rw [generator_smul,generator_smul,overlap_scale,overlap_scale,rat_star,← rat_mul] at h
  have hn : rat (q*q) ≠ 0 := by
    intro hz
    have hh : q*q=0 := rat_inj (q := 0) hz
    exact (Rat.ne_of_lt (Rat.mul_pos hq hq)) hh.symm
  have hi : (rat (q*q))⁻¹*rat (q*q)=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
  have he := congrArg (fun z => (rat (q*q))⁻¹*z) h
  grind only

end Concise.NativeSelection
