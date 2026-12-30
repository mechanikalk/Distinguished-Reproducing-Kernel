import BSlCancel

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

/-- A constant factor commutes with each spacing, including misses. -/
theorem bsl_column (w : rw_marked Q e o f M D P) (out : BOData Q e o G)
    (ra : Aligned Q e a)
    (scale : ∀ q x y, rc_count Q e o q → ¬ SameRow Q q o →
      F q x → G q y → am_mul Q e o a x y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (l : BKStride Q e o F d n x) (r : BKStride Q e o G d n y) :
    am_mul Q e o a x y := by
  have col := bk_stride w out hd nd
  rcases l with ⟨q,hq,dq,qx⟩|⟨miss,xo⟩
  · have nq := fun qo => nn ((am_zero w dq).mpr (.inr qo))
    obtain ⟨z,qz⟩ := out.1 q hq nq
    exact am_move w (scale q x z hq nq qx qz) am_refl am_refl
      (col.2.2 n n z y hn nn am_refl (.inl ⟨q,hq,dq,qz⟩) r)
  exact am_move w (am_zero_right w ra) am_refl (am_rev xo)
    (col.2.2 n n o y hn nn am_refl (.inr ⟨miss,am_refl⟩) r)

/-- Read the divisor sum by its existing cofactor column. -/
theorem bsl_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (ra : Aligned Q e a)
    (scale : ∀ q x y, rc_count Q e o q → ¬ SameRow Q q o →
      F q x → G q y → am_mul Q e o a x y)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (l : BODiv Q e o F n x) (r : BODiv Q e o G n y) : am_mul Q e o a x y := by
  obtain ⟨u,first⟩ := bo_exists w (bk_column w data hn nn) (rc_null am_refl) hn
  obtain ⟨v,last⟩ := bo_exists w (bk_column w out hn nn) (rc_null am_refl) hn
  have uv := bl_fold_scale (F:=fun d v => BKStride Q e o F d n v) w (bk_column w out hn nn) ra
    (fun _ _ _ hd nd => bsl_column w out ra scale hd nd hn nn) first last
  exact am_move w uv am_refl (am_rev (bk_div w data hn nn hn (bo_inside w) l first))
    (am_rev (bk_div w out hn nn hn (bo_inside w) r last))

theorem bsl_total (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (ra : Aligned Q e a)
    (scale : ∀ q x y, rc_count Q e o q → ¬ SameRow Q q o →
      F q x → G q y → am_mul Q e o a x y)
    (l : BOTotal Q e o F n x) (r : BOTotal Q e o G n y) : am_mul Q e o a x y :=
  bl_fold_scale (F:=BOScan Q e o F o) w (bo_sum_data w out) ra
    (fun _ _ _ _ _ => bl_fold_scale w out ra scale) l r

#print axioms bsl_column
#print axioms bsl_pass
#print axioms bsl_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
