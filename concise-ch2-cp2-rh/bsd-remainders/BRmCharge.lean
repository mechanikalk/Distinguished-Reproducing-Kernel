import BRmPrice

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

/-- Charge only the retained terms of the last-block scan. -/
theorem brm_charge (w : rw_marked Q e o f M D P) (hc : rc_count Q e o c)
    (hn : rc_count Q e o n) (cn : am_mul Q e o c n l)
    (atD : ∀ d v u x y z, rc_count Q e o d → ¬ SameRow Q d o →
      BRmEnd Q e o G n d v → BKAt Q e o (BAOnes Q e) n d u → am_mul Q e o k v x →
      am_mul Q e o c n y → IntrinsicSum Q u y z → Box Q e o x z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (left : BFsKeep Q o (BQrOuter Q e o t) (BRmEnd Q e o G n) d a)
    (right : BLAt Q e o (BAOnes Q e) (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n d b)
    (count : BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e) d i)
    (ka : am_mul Q e o k a x) (li : am_mul Q e o l i y)
    (byz : IntrinsicSum Q b y z) : Box Q e o x z := by
  obtain ⟨h,u,dh,du,hu⟩ := right
  rcases count with ⟨hit,ie⟩|⟨miss,io⟩
  · have read := (left.resolve_right (fun bad => bad.1 hit)).2
    have he := (dh.resolve_right (fun bad => bad.1 hit)).2
    have yl := am_congr w li (am_one_right w (cd_axis w (count_mul w hc hn cn))) am_refl ie
    exact atD d a u x y z hd nd read du ka
      (am_move w cn am_refl am_refl (am_rev yl))
      ((ag_rows w (am_congr w hu am_one_left he am_refl) am_refl am_refl).mp byz)
  have ao := (left.resolve_left (fun bad => miss bad.1)).2
  have ho := (dh.resolve_left (fun bad => miss bad.1)).2
  have bo := (am_zero w hu).mpr (.inl ho)
  have yo := (am_zero w li).mpr (.inr io)
  have zo := am_trans (am_rev ((rc_add_zero w yo).mp byz)) bo
  exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans ((am_zero w ka).mpr (.inr ao)) (am_rev zo))⟩

#print axioms brm_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
