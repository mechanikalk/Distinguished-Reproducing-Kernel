import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B R U V : X}

/-- Compare the repeated parts of the two gaps at the same input.
    The multiplier is measured without reference to a height estimate. -/
def AbcDirectStep (Q : X → X → Prop) (e o a b c d x y z U : X) : Prop :=
  rpow_at Q e o a d x ∧ rpow_at Q e o c d z ∧ IntrinsicSum Q x y z ∧
    rc_count Q e o U ∧ ∃ A B, AbcRepeatLeg Q e o b A ∧ AbcRepeatLeg Q e o y B ∧
      am_mul Q e o A U B

theorem abc_direct_unique (w : rw_marked Q e o f M D P) {X' Y Z : X}
    (nb : ¬ SameRow Q b o) (ny : ¬ SameRow Q y o)
    (left : AbcDirectStep Q e o a b c d x y z U)
    (right : AbcDirectStep Q e o a b c d X' Y Z V) :
    SameRow Q x X' ∧ SameRow Q y Y ∧ SameRow Q z Z ∧ SameRow Q U V := by
  obtain ⟨ax,cz,xy,_,A,B,ba,yb,ab⟩ := left
  obtain ⟨aX,cZ,XY,_,C,G,bc,yg,cg⟩ := right
  have xX := rpow_unique w ax aX
  have zZ := rpow_unique w cz cZ
  have yY := (an_group w).cancel ((ag_rows w xX am_refl am_refl).mp xy) XY zZ
  have ac := abc_repeat_leg_unique w nb ba bc am_refl
  have bg := abc_repeat_leg_unique w ny yb yg yY
  obtain ⟨_,_,_,pa⟩ := ba
  have na : ¬ SameRow Q A o := fun ao => nb ((am_zero w pa).mpr (.inr ao))
  exact ⟨xX,yY,zZ,(am_cancel w na ab (am_move w cg (am_rev ac) am_refl am_refl)).mpr bg⟩

/-- Composing two power readings multiplies their gap multipliers.
    The intermediate repeated part cancels by row agreement. -/
theorem abc_direct_compose (w : rw_marked Q e o f M D P) {X' Y Z W : X}
    (ny : ¬ SameRow Q y o)
    (first : AbcDirectStep Q e o a b c d x y z U)
    (next : AbcDirectStep Q e o x y z k X' Y Z V)
    (dk : am_mul Q e o d k l) (UV : am_mul Q e o U V W) :
    AbcDirectStep Q e o a b c l X' Y Z W := by
  obtain ⟨ax,cz,_,hu,A,B,ba,yb,au⟩ := first
  obtain ⟨xX,zZ,XY,hv,C,G,yc,yg,cv⟩ := next
  have bc := abc_repeat_leg_unique w ny yb yc am_refl
  obtain ⟨p,_,aw⟩ := cd_mul w ba.1 (count_mul w hu hv UV)
  have pg := am_congr w (am_compose w au UV aw) cv bc am_refl
  exact ⟨abc_power_iterate w ax xX dk,abc_power_iterate w cz zZ dk,XY,count_mul w hu hv UV,
    A,G,ba,yg,am_move w aw am_refl am_refl pg⟩

#print axioms AbcDirectStep
#print axioms abc_direct_unique
#print axioms abc_direct_compose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
