import BSlScale
import BSlStride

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A spaced copy with a nonzero coefficient keeps and reflects every
    further growth test. Neither sequence must come from an equation. -/
theorem bsl_copy (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : Whole Q e o a) (na : ¬ SameRow Q a o)
    (rel : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BKStride Q e o F d n x → G n y → am_mul Q e o a x y)
    (hj : rc_count Q e o j) : BOFades Q e o G j ↔ BOFades Q e o F j := by
  have ra := am_star_axis w (whole_real w ha)
  obtain ⟨U,path⟩ := bo_supply (F:=F) hj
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
  obtain ⟨src,V,dst,old,scale⟩ := lift
  have left := bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl)
    old am_refl
  have right := bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl)
    path am_refl
  have sign := bsl_scale w (bk_stride w src hd nd) dst ha na scale
  exact left.trans (sign.trans (Iff.trans
    ⟨bsl_stride w src hd nd,be_forward_stride w src hd nd⟩ right.symm))

#print axioms bsl_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
