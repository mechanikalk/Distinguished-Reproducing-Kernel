import BJtPass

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

theorem bjt_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : Whole Q e o a)
    (rel : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BKStride Q e o F d n x → G n y → am_mul Q e o a x y)
    (path : BORepeat Q e o F j U) :
    ∃ V, BOData Q e o V ∧ BORepeat Q e o G j V ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
        BKStride Q e o U d n x → V n y → am_mul Q e o a x y := by
  have ra := am_star_axis w (whole_real w ha)
  have lift : BOData Q e o U ∧ ∃ V, BOData Q e o V ∧ BORepeat Q e o G j V ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
        BKStride Q e o U d n x → V n y → am_mul Q e o a x y := by
    refine path (fun i R => BOData Q e o R ∧ ∃ S, BOData Q e o S ∧ BORepeat Q e o G i S ∧
      ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
        BKStride Q e o R d n x → S n y → am_mul Q e o a x y)
      (fun _ io => ⟨data,G,out,bo_begin io,rel⟩) ?_
    rintro _ _ R ⟨src,S,dst,old,scale⟩ step
    refine ⟨bo_repeat_data w src,_,bo_repeat_data w dst,bo_more old step,?_⟩
    intro n x y hn nn atX atY
    have col := bk_stride w src hd nd
    obtain ⟨z,atZ⟩ := (bo_repeat_data w col).1 n hn nn
    exact am_move w (bsl_pass w col dst ra scale hn nn atZ atY) am_refl
      (be_scan_stride w src hd nd n z x hn nn atZ atX) am_refl
  exact lift.2

/-- Only totals through the given endpoint enter this estimate. -/
theorem bjt_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (hb : Whole Q e o b) (law : BJtLaw Q e o p b F G)
    (hr : rc_count Q e o r) (br : Box Q e o b r) (rl : IntrinsicSum Q r e l)
    (hk : rc_count Q e o k) (ha : rc_count Q e o a) (lt : am_mul Q e o l a t)
    (hn : rc_count Q e o n)
    (early : ∀ j u, rc_count Q e o j → Within Q e o j n →
      BOTotal Q e o F j u → BEBox Q e o k a j u)
    (read : BOTotal Q e o G n z) : BEBox Q e o k t n z := by
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w hk (count_mul w (rc_succ hr rl) ha lt) no read
  obtain ⟨x,nx⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,ny⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨u,v,bx,py,zv⟩ := bjt_total w data out hp hb law n x y z hn nn nx ny read
  obtain ⟨j,_,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨i,hi,ra⟩ := cd_mul w hr ha
  have second : BEBox Q e o j a n y := by
    refine be_stride w data hp.1 hp.2.1 hk ha pk hn nn ?_ ny
    intro m z hm near
    obtain ⟨g,hg,_,mg⟩ := be_earlier w hp.1 hp.2.1 hp.2.2.1 nn hm near
    exact early m z hm ⟨g,hg,mg⟩
  exact be_diff w hk hi ha (be_times w br bx ra (early n x hn (bo_inside w) nx))
    (be_factor w hk pk py second) zv (ad_right w (an_group w) rl ra am_one_left lt)

#print axioms bjt_lift
#print axioms bjt_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
