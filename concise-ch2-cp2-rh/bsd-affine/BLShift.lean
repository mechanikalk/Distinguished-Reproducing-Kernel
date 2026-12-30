import BLUnique
import BLPass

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The empty prefix leaves the unit as the first weight. -/
theorem bl_weight_one (w : rw_marked Q e o f M D P) : BLWeight Q e o F e e := by
  have first := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact bl_take (rc_null am_refl) first (bo_start am_refl am_refl) first

/-- The return in either order determines its other reading uniquely. -/
theorem bl_twice (w : rw_marked Q e o f M D P) (data : BOData Q e o F) (unit : F e e) :
    BOAgree Q e o F (BLWeight Q e o (BLWeight Q e o F)) :=
  bl_unique w (bl_data w data) (bl_weight_one w) data
    (bl_flip w data (bl_data w data) (bl_reproduce w data unit))

/-- One divisor pass on the new weights recovers the old weights. -/
theorem bl_shift (w : rw_marked Q e o f M D P) (data : BOData Q e o F) (unit : F e e) :
    BOAgree Q e o (BODiv Q e o (BLWeight Q e o (BODiv Q e o F))) (BLWeight Q e o F) := by
  have layer := bo_repeat_data w data
  have one : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) unit
  have coeff := bl_data w layer
  exact bl_unique w data unit (bo_repeat_data w coeff)
    (bl_pass w data coeff (bl_reproduce w layer one))

/-- Move passes one at a time across the same return. The two scans
    can use different representatives of each intermediate depth. -/
theorem bl_climb (w : rw_marked Q e o f M D P) (data : BOData Q e o F) (unit : F e e)
    (path : BORepeat Q e o F j G) (back : BORepeat Q e o (BLWeight Q e o G) j I) :
    BOAgree Q e o I (BLWeight Q e o F) := by
  let test := fun n (R : X → X → Prop) =>
    (rc_count Q e o n ∧ BOData Q e o R ∧ R e e) ∧
      ∀ H, BOData Q e o H → BLReturn Q e o R H → ∀ k T,
        BORepeat Q e o H k T → SameRow Q n k → BLReturn Q e o F T
  have result : test j G := by
    refine path test ?_ ?_
    · intro n no
      refine ⟨⟨rc_null no,data,unit⟩,?_⟩
      intro H coeff ret k T steps
      refine bo_last steps (fun i S => SameRow Q n i → BLReturn Q e o F S)
        (fun _ _ _ => ret) ?_
      intro i l S prev il nl
      exact (roc_live w (bo_layer w coeff prev).1 il (am_trans (am_rev nl) no)).elim
    rintro a b R ⟨⟨ha,src,one⟩,ih⟩ ab
    refine ⟨⟨rc_succ ha ab,bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) one⟩,?_⟩
    intro H coeff ret k T steps
    refine bo_last steps (fun i S => SameRow Q b i → BLReturn Q e o F S)
      (fun _ io bi => (roc_live w ha ab (am_trans bi io)).elim) ?_
    intro i l S prev il bl
    have shifted : BORepeat Q e o (BODiv Q e o H) i (BODiv Q e o S) :=
      prev (fun x U => BORepeat Q e o (BODiv Q e o H) x (BODiv Q e o U))
        (fun _ => bo_begin) (fun _ _ _ => bo_more)
    exact ih _ (bo_repeat_data w coeff) (bl_pass w src coeff ret)
      i _ shifted (rc_injective w ab il bl)
  have src := result.1.2.1
  have coeff := bl_data w src
  exact bl_unique w data unit (bo_layer w coeff back).2
    (result.2 _ coeff (bl_reproduce w src result.1.2.2) j I back am_refl)

#print axioms bl_weight_one
#print axioms bl_twice
#print axioms bl_shift
#print axioms bl_climb
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
