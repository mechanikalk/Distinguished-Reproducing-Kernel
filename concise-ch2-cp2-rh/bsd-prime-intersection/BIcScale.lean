import BIcStep
import BIcPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At the empty intersection all positive entries survive. -/
theorem bic_unit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (path : BORepeat Q e o F i G)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o e) F) i H)
    (total : BOTotal Q e o H n z) (hn : rc_count Q e o n) :
    ∃ x, BOTotal Q e o G n x ∧ SameRow Q x z := by
  obtain ⟨x,read⟩ := bo_exists w (bo_sum_data w (bo_layer w data path).2) (rc_null am_refl) hn
  refine ⟨x,read,bic_same w data (bfs_keep w data (bic_test w (count_one w))) ?_ path more read total⟩
  intro m a b hm nm fa cut
  exact data.2.2 m m a b hm nm am_refl fa
    (cut.resolve_right (fun no => no.1 ⟨m,hm,am_one_left⟩)).2

/-- From a signed square bound on just the original prefix through m,
    obtain the bound multiplied by (d/s)^j on the entire prefix through
    u m of the intersection of j distinct prime directions, product u. -/
theorem bic_scale (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BIcProduct Q e o t j u) :
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z := by
  have hs := rc_succ hd ds
  refine (prod (fun j u => rc_count Q e o j ∧ rc_count Q e o u ∧
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z)
    ?_ ?_).2.2
  · intro j jo
    refine ⟨rc_null jo,count_one w,?_⟩
    intro x y a b c H n z sx dy xk yr em more hn nc total
    have xe := (rpow_zero_iff w (cd_axis w hs) jo).mp sx
    have ye := (rpow_zero_iff w (cd_axis w hd) jo).mp dy
    have cm := am_congr w em am_one_left am_refl am_refl
    obtain ⟨v,orig,vz⟩ := bic_unit w (bu_data w (bu_law w hA hB hh)) path more total hn
    have nm := within_trans w nc ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr cm⟩
    obtain ⟨l,q,g,kv,sq,rq,bound⟩ := early n v hn nm orig
    exact ⟨l,q,g,am_move w kv (am_congr w am_one_left xk (am_rev xe) am_refl) vz am_refl,sq,
      am_move w rq (am_congr w am_one_left yr (am_rev ye) am_refl) am_refl am_refl,bound⟩
  rintro j l u p v ⟨hj,hu,ih⟩ jl hp pt fresh pu
  refine ⟨rc_succ hj jl,count_mul w hp.1 hu pu,?_⟩
  intro x y a b c H n z sx dy xk yr vm more hn nc total
  obtain ⟨X',sx',hx⟩ := bmo_pow w hs hj
  obtain ⟨Y',dy',hy⟩ := bmo_pow w hd hj
  obtain ⟨A',ha,Xk⟩ := cd_mul w hx hk
  obtain ⟨B',hb,Yr⟩ := cd_mul w hy hr
  obtain ⟨C',hc,um⟩ := cd_mul w hu hm
  have sa := bhc_assoc w ((rpow_step w sx' jl).mp sx) Xk xk
  have db := bhc_assoc w ((rpow_step w dy' jl).mp dy) Yr yr
  refine bic_step w hA hB hh hd ds gap hu hp pt fresh pu ha hb sa db hn more ?_ total
  intro R old m' z' q hm' pm qn read
  exact ih X' Y' A' B' C' R m' z' sx' dy' Xk Yr um old hm'
    (be_order w hp.1 hp.2.1 hm' hc pm (bhc_assoc w pu um vm) (within_trans w qn nc)) read

#print axioms bic_unit
#print axioms bic_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
