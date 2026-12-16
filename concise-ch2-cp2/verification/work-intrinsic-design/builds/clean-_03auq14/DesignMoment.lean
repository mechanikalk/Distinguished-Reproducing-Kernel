import ClaudeDesign

/- Reproduction separates the mixed and second moments. A finite
   positive combination then exhibits a phase moved by conjugation. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld RingFast
variable {F : Type} [Fld F] {L : (P3 F → F) → F}

theorem chart_kernel (s t : F) (z : P3 F) :
    kk (up (s,t)) z = cu (z.1† + s*z.2.1† + t*z.2.2†) :=
  congrArg cu (by xring [hh,up])

theorem mixed_image (lin : Linear L) (r : ChartReproduces L) (y : Pt F) :
    L (Hm y) = four * six * (y.1† * y.2†) := by
  refine (lin4 lin 𝟙 (-𝟙) (-𝟙) 𝟙 (fun z => kk (up (𝟙, 𝟙)) z * kk z (up y))
    (fun z => kk (up (𝟙, -𝟙)) z * kk z (up y)) (fun z => kk (up (-𝟙, 𝟙)) z * kk z (up y))
    (fun z => kk (up (-𝟙, -𝟙)) z * kk z (up y))).trans ?_
  rw [r,r,r,r,chart_kernel,chart_kernel,chart_kernel,chart_kernel,comb4,mixed]
  xring [up]

theorem second_image (lin : Linear L) (r : ChartReproduces L) (y : Pt F) :
    L (Hs y) = six * (y.1† * y.1†) := by
  refine (lin3 lin 𝟙 𝟙 (-two) (fun z => kk (up (𝟙, 𝟘)) z * kk z (up y))
    (fun z => kk (up (-𝟙, 𝟘)) z * kk z (up y)) (fun z => kk (up (𝟘, 𝟘)) z * kk z (up y))).trans ?_
  rw [r,r,r,chart_kernel,chart_kernel,chart_kernel,comb3,second1]
  xring [up]

theorem moments_differ (lin : Linear L) (r : ChartReproduces L) :
    L Gm ≠ L (fun z => four * four * Gs z) := by
  have mixedL : L Gm = four * (four * six) := by
    refine (lin4 lin 𝟙 (-𝟙) (-𝟙) 𝟙 (Hm (𝟙, 𝟙)) (Hm (𝟙, -𝟙))
      (Hm (-𝟙, 𝟙)) (Hm (-𝟙, -𝟙))).trans ?_
    rw [mixed_image lin r,mixed_image lin r,mixed_image lin r,mixed_image lin r]
    xring [four,two]
  have secondL : L Gs = 𝟘 := by
    refine (lin3 lin 𝟙 𝟙 (-two) (Hs (𝟘, 𝟙)) (Hs (𝟘, -𝟙)) (Hs (𝟘, 𝟘))).trans ?_
    rw [second_image lin r,second_image lin r,second_image lin r]
    xring
  rw [lin.smul,mixedL,secondL,mul_zero]
  exact mul_ne (mul_ne two_ne two_ne) (mul_ne (mul_ne two_ne two_ne) six_ne)

theorem mixed_sample (y : Pt F) (z : P3 F) :
    Hm y z = four * six * (z.1† * z.2.1† * z.2.2†) * kk z (up y) := by
  unfold Hm
  rw [chart_kernel,chart_kernel,chart_kernel,chart_kernel,comb4B,mixed]

theorem second_sample (y : Pt F) (z : P3 F) :
    Hs y z = six * (z.1† * (z.2.1† * z.2.1†)) * kk z (up y) := by
  unfold Hs
  rw [chart_kernel,chart_kernel,chart_kernel,comb3B,second1]

theorem fixed_moments (z : P3 F) (eq : (z.2.1† * z.2.2)† = z.2.1† * z.2.2) :
    Gm z = four * four * Gs z := by
  have part : z.2.1 * z.2.2† = z.2.1† * z.2.2 := by
    rw [cjM,cjJ] at eq
    exact eq
  have split : Gm z =
      four*six*(z.1†*z.2.1†*z.2.2†) * (four*six*(z.1*z.2.1*z.2.2)) := by
    unfold Gm
    rw [mixed_sample,mixed_sample,mixed_sample,mixed_sample,comb4C]
    apply congrArg (fun t => four*six*(z.1†*z.2.1†*z.2.2†) * t)
    xring [kk,hh,up,cu,four,six,two,three]
  have side : Gs z = six*(z.1†*(z.2.1†*z.2.1†)) * (six*(z.1*(z.2.2*z.2.2))) := by
    unfold Gs
    rw [second_sample,second_sample,second_sample,comb3C]
    apply congrArg (fun t => six*(z.1†*(z.2.1†*z.2.1†)) * t)
    xring [kk,hh,up,cu,six,two,three]
  rw [split,side]
  refine Eq.trans (b := four*four*(six*six)*(z.1†*z.1)*(z.2.1†*z.2.2)*(z.2.1*z.2.2†)) ?_ ?_
  · xring
  rw [part]
  xring

theorem separate_sample (p : PosComb L) (f g : P3 F → F)
    (diff : L f ≠ L g) : ∃ z, f z ≠ g z := by
  induction p with
  | point z => exact ⟨z,diff⟩
  | @add A B _ _ a b =>
    rcases Fld.dec (A f) (A g) with eq|ne
    · exact b fun e => diff (by
        show A f + B f = A g + B g
        rw [eq,e])
    exact a ne
  | scale c _ a =>
    exact a fun e => diff (congrArg (fun t : F => c * c† * t) e)

theorem moved_scalar (p : PosComb L) (r : ChartReproduces L) : ∃ a : F, a† ≠ a := by
  obtain ⟨z,ne⟩ := separate_sample p _ _ (moments_differ p.linear r)
  exact ⟨z.2.1† * z.2.2,fun eq => ne (fixed_moments z eq)⟩

#print axioms chart_kernel
#print axioms mixed_image
#print axioms second_image
#print axioms moments_differ
#print axioms mixed_sample
#print axioms second_sample
#print axioms fixed_moments
#print axioms separate_sample
#print axioms moved_scalar
end Concise.ClaudeModel.Design
