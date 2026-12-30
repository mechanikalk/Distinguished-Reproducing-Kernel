import BSmCommute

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

/-- Passing on either side of the same product gives the same row.
    No factorization of the two inputs is needed. -/
theorem bsm_move (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G) :
    BOAgree Q e o (BDsPass Q e o F (BODiv Q e o G)) (BDsPass Q e o (BODiv Q e o F) G) := by
  intro n x y hn nn left right
  obtain ⟨u,first⟩ := (bo_repeat_data w (bds_data w data coeff)).1 n hn nn
  obtain ⟨v,last⟩ := (bo_repeat_data w (bds_data w coeff data)).1 n hn nn
  obtain ⟨s,other⟩ := (bds_data w (bo_repeat_data w coeff) data).1 n hn nn
  have xs := bds_flip w data (bo_repeat_data w coeff) n x s hn nn left other
  have vs := bsm_commute w coeff data n v s hn nn last other
  have vu := bo_forward w (bds_data w data coeff) (bds_flip w coeff data) last first
  have uy := bsm_commute w data coeff n u y hn nn first right
  exact am_trans xs (am_trans (am_rev vs) (am_trans vu uy))

/-- Move the pass from the spacing weights to the signed entries in
    the original double total. Both presentations have the same endpoint. -/
theorem bsm_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G) (hn : rc_count Q e o n)
    (l : BOScan Q e o (BLAt Q e o F (BODiv Q e o G) n) o n x)
    (r : BOScan Q e o (BLAt Q e o (BODiv Q e o F) G n) o n y) :
    SameRow Q x y := by
  have df := bo_repeat_data w data
  have dg := bo_repeat_data w coeff
  have left := bds_data w data dg
  have right := bds_data w df coeff
  obtain ⟨a,ta⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨b,tb⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have xa := bk_same w (bl_at_data w data dg hn) l (bds_fold w data dg hn ta)
  have by' := bk_same w (bl_at_data w df coeff hn) (bds_fold w df coeff hn tb) r
  have ab := bk_total_prefix w right
    (fun d u v hd nd _ => bsm_move w data coeff d u v hd nd) ta tb
  exact am_trans xa (am_trans ab by')

#print axioms bsm_move
#print axioms bsm_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
