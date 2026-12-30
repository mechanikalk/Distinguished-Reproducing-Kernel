import ThermalModeRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Non-strict comparison by a nonnegative measured increment. -/
def RadialLe (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q x d y

theorem thermal_le_same (w : rw_marked Q e o f M D P)
    (xy : SameRow Q x y) : RadialLe Q e o x y :=
  ⟨o,ro_zero,(rc_add_zero w am_refl).mpr xy⟩

theorem thermal_le_trans (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yz : RadialLe Q e o y z) : RadialLe Q e o x z := by
  obtain ⟨a,pa,xa⟩ := xy
  obtain ⟨b,pb,yb⟩ := yz
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,ro_add w pa pb ab,az_rotate w xa ab yb⟩

theorem thermal_le_add (w : rw_marked Q e o f M D P)
    (xa : RadialLe Q e o x a) (yb : RadialLe Q e o y b)
    (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) : RadialLe Q e o z c := by
  obtain ⟨i,pi,xi⟩ := xa
  obtain ⟨j,pj,yj⟩ := yb
  obtain ⟨t,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  exact ⟨t,ro_add w pi pj ij,raq_medial w xi yj xy ij ab⟩

theorem thermal_le_cancel (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y z) (xb : IntrinsicSum Q x b c)
    (zc : RadialLe Q e o z c) : RadialLe Q e o y b := by
  obtain ⟨d,pd,zd⟩ := zc
  exact ⟨d,pd,an_swap w (az_difference w zd xb xy)⟩

theorem thermal_le_scale (w : rw_marked Q e o f M D P)
    (pm : ro_real_square Q e o m) (xy : RadialLe Q e o x y)
    (mx : am_mul Q e o m x a) (my : am_mul Q e o m y b) : RadialLe Q e o a b := by
  obtain ⟨d,pd,xd⟩ := xy
  obtain ⟨t,md,_⟩ := am_total w (ad_axis w mx) d
  exact ⟨t,ro_product w pm pd md,ag_distrib w xd mx md my⟩

theorem thermal_le_lt (w : rw_marked Q e o f M D P)
    (xy : RadialLe Q e o x y) (yz : ro_less Q e o y z) : ro_less Q e o x z := by
  obtain ⟨a,pa,xa⟩ := xy
  obtain ⟨b,pb,yb⟩ := yz
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,ro_rise w pa pb ab,az_rotate w xa ab yb⟩

#print axioms RadialLe
#print axioms thermal_le_same
#print axioms thermal_le_trans
#print axioms thermal_le_add
#print axioms thermal_le_cancel
#print axioms thermal_le_scale
#print axioms thermal_le_lt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
