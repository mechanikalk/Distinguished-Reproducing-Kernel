import NativeSamplingPositive

/-! The same trace-shifted generator on every finite row. Conjugate
symmetry and skewness hold before any admission or normalization test. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeReturnObservations
open NativeCompletedScalarAlgebra NativeSelection
variable {m : Nat}

theorem overlap_star (x y : Vec m) : star (overlap x y)=overlap y x := by
  unfold overlap
  induction m with
  | zero => exact star_zero
  | succ m ih =>
    rw [sum,sum,star_add,star_mul,star_involutive,
      ih (fun i => x i.succ) (fun i => y i.succ)]
    grind only

theorem pairTrace_overlap (u v : Vec m) : pairTrace u v=overlap u v-overlap v u := by
  have h : (fun i => u i*star (v i)-v i*star (u i)) =
      (fun i => u i*star (v i)+(-1)*(v i*star (u i))) := by
    funext i
    grind only
  unfold pairTrace overlap
  rw [h,sum_add,sum_mul]
  grind only

theorem generator_overlap (u v x y : Vec m) :
    overlap (generator u v x) y =
      overlap x v*overlap u y+(-overlap x u)*overlap v y+pairTrace u v*overlap x y := by
  have h : (fun i => generator u v x i*star (y i)) =
      (fun i => overlap x v*(u i*star (y i))+(-overlap x u)*(v i*star (y i))+
        pairTrace u v*(x i*star (y i))) := by
    funext i
    unfold generator
    grind only
  change sum m (fun i => generator u v x i*star (y i))=_
  rw [h,sum_add,sum_add,sum_mul,sum_mul,sum_mul]
  rfl

theorem generator_skew (u v x y : Vec m) :
    overlap (generator u v x) y= -overlap x (generator u v y) := by
  have hs : star (pairTrace u v)= -pairTrace u v := by
    rw [pairTrace_overlap]
    change star (overlap u v+ -overlap v u)=_
    rw [star_add,star_neg,overlap_star,overlap_star]
    grind only
  rw [← overlap_star (generator u v y) x,generator_overlap,generator_overlap]
  simp only [star_add,star_mul,star_neg,overlap_star,hs]
  grind only

theorem anchor_response (u v : Vec m) :
    overlap (generator u v u) u=2*pairTrace u v*overlap u u := by
  rw [generator_overlap,pairTrace_overlap]
  grind only

end Concise.NativeReturnObservations
