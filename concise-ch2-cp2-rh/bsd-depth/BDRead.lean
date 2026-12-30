import RHShift
import BMShift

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Read the product and squared difference from the same
    complementary rows. No adjoint or zero condition. -/
def BDRead (Q : X → X → Prop) (e o x y u z : X) : Prop :=
  IntrinsicSum Q x y e ∧ am_mul Q e o x y u ∧
    ∃ a, IntrinsicSum Q y a x ∧ am_mul Q e o a a z

theorem bd_read (w : rw_marked Q e o f M D P) (rx : Aligned Q e x) :
    ∃ y u z, BDRead Q e o x y u z := by
  obtain ⟨y,xy⟩ := (an_group w).reversible.onto x e
  obtain ⟨u,prod,_⟩ := am_total w rx y
  obtain ⟨a,ya⟩ := (an_group w).reversible.onto y x
  obtain ⟨z,aa,_⟩ := am_total w (az_diff_axis w (az_diff_axis w rx am_unit xy) rx ya) a
  exact ⟨y,u,z,xy,prod,a,ya,aa⟩

theorem bd_axis (w : rw_marked Q e o f M D P) (read : BDRead Q e o x y u z) :
    Aligned Q e x ∧ Aligned Q e y ∧ Aligned Q e u ∧ Aligned Q e z := by
  obtain ⟨xy,prod,_,_,aa⟩ := read
  have rx := ad_axis w prod
  have ry := az_diff_axis w rx am_unit xy
  exact ⟨rx,ry,am_closed w prod ry,am_closed w aa (ad_axis w aa)⟩

/-- This uses the original RH Casimir. Four times the product
    cancels it before any condition on the phase. -/
theorem bd_casimir (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (read : BDRead Q e o x y u z) (ju : am_mul Q e o j u U) :
    ∃ c, Casimir Q e o x c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q U c o := by
  have grp := an_group w
  obtain ⟨xy,prod,a,ya,aa⟩ := read
  obtain ⟨v,uv⟩ := grp.reversible.onto u o
  obtain ⟨b,vv⟩ := grp.reversible.toProbeSum.total v v
  obtain ⟨c,bb⟩ := grp.reversible.toProbeSum.total b b
  obtain ⟨_,ce⟩ := grp.reversible.toProbeSum.total c e
  have sq := shift_square w xy prod uv vv bb ce ya
  have cz := (ag_rows w am_refl am_refl (am_congr w sq aa am_refl am_refl)).mp ce
  have jv := am_compose w nn ((ri_double w two).mpr vv) ((ri_double w two).mpr bb)
  exact ⟨c,⟨y,u,v,b,xy,prod,uv,vv,bb⟩,cz,ag_distrib w uv ju jv (am_zero_right w (ad_axis w ju))⟩

#print axioms BDRead
#print axioms bd_read
#print axioms bd_axis
#print axioms bd_casimir
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
