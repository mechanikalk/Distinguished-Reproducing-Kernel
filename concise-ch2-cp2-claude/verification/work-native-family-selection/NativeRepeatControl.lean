import NativeReturnLoop

/-! A doubled quarter turn sends a rescaled entering cubic to the prescribed
profile. Both readings hold on that first output. A second pullback breaks
the match, so the repetition condition is essential. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeReturnObservations
open NativeCompletedScalarAlgebra NativeSelection

theorem repeat_control :
    ∃ (u v : Vec 2) (k : ChartKernel true 2),
      pull u v k=canonical true 2 ∧ samples u v (pull u v k) ∧ overlap u u≠1 ∧
      pull u v (pull u v k)≠pull u v k := by
  let a : Scalar := (2 : Scalar)⁻¹
  let u := vec a 0
  let v := vec 0 4
  let k : ChartKernel true 2 := fun x y => (1+a*a*overlap x.val y.val)^3
  have ha : 2*a=1 := NativeCauchyScalars.half_doubles
  have h₂ : star (2 : Scalar)=2 := NativeCauchyScalars.star_nat 2
  have h₄ : star (4 : Scalar)=4 := NativeCauchyScalars.star_nat 4
  have hs : star a=a := (NativeCauchyScalars.star_inverse 2).trans
    (congrArg (fun x : Scalar => x⁻¹) h₂)
  have h₀ : u 0=a := rfl
  have h₁ : u 1=0 := rfl
  have k₀ : v 0=0 := rfl
  have k₁ : v 1=4 := rfl
  have hb : pairTrace u v=0 := by
    rw [pairTrace_overlap,overlap_two,overlap_two,h₀,h₁,k₀,k₁,star_zero]
    grind only
  have hu : 4*overlap u u=1 := by
    rw [overlap_two,h₀,h₁,hs]
    grind only
  have hg (x : Vec 2) : generator u v x=vec (2*x 1) (-(2*x 0)) := by
    apply vec_ext
    · change generator u v x 0=2*x 1
      rw [generator,hb,overlap_two,h₀,k₀,k₁,h₄,star_zero]
      grind only
    · change generator u v x 1= -(2*x 0)
      rw [generator,hb,overlap_two x u,h₀,h₁,k₁,hs,star_zero]
      grind only
  have hd (x y : Vec 2) :
      overlap (generator u v x) (generator u v y)=4*overlap x y := by
    rw [hg,hg,overlap_two,overlap_two]
    change 2*x 1*star (2*y 1)+ -(2*x 0)*star (-(2*y 0))=_
    rw [star_neg,star_mul,star_mul,h₂]
    grind only
  have hp : pull u v k=canonical true 2 := by
    funext x y
    change (1+a*a*overlap (generator u v x.val) (generator u v y.val))^3=
      (1+overlap x.val y.val)^3
    rw [hd,show a*a*(4*overlap x.val y.val)=overlap x.val y.val by grind only]
  have hr : samples u v (pull u v k) := by
    rw [hp]
    change (1+overlap (generator u v u) u)^3=1 ∧
      (1+overlap (generator u v (generator u v u)) u)^3=0
    rw [anchor_response,hb,generator_skew,hd,hu]
    constructor <;> grind only
  have hn : overlap u u≠1 := by
    intro h
    have ht : (3 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=3) (by decide)
    grind only
  exact ⟨u,v,k,hp,hr,hn,fun h => hn ((select (u:=u) (v:=v) (k:=k) ⟨hp,h,hr⟩ true).1)⟩

end Concise.NativeReturnObservations
