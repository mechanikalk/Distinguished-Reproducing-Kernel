import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c l n r t W : X}

/-- Compare Wa with the two successive multiples lc and lc+c. -/
def AbcSlopeSlot (Q : X → X → Prop) (e o W a c l : X) : Prop :=
  ∃ x y z, am_mul Q e o W a x ∧ am_mul Q e o l c y ∧ IntrinsicSum Q y c z ∧
    Within Q e o y x ∧ Smaller Q e o x z

/-- Division of Wa by c gives a slot. Since a < c and W is
    positive, the lower endpoint is strictly below Wc. -/
theorem abc_slope_slot (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o) :
    ∃ l, rc_count Q e o l ∧ Smaller Q e o l W ∧ AbcSlopeSlot Q e o W a c l := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,nb,_,sum,_⟩ := point
  obtain ⟨x,hx,Wa⟩ := cd_mul w hW ha
  obtain ⟨l,g,hl,hg,⟨d,hd,nd,gd⟩,y,cl,yg⟩ := residue_exists w hx hc nc
  obtain ⟨z,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  have lc := aq_comm w cl (cd_axis w hl)
  have yx : Within Q e o y x := ⟨g,hg,yg⟩
  obtain ⟨v,_,Wc⟩ := cd_mul w hW hc
  have xv := (abc_dilate w ha hc hW nW Wa Wc).mp ⟨b,hb,nb,sum⟩
  have lW := (abc_order w hW hl).resolve_left fun Wl =>
    read_no_back w xv (within_trans w (abc_mul_mono w hW hc Wl (abc_within_self w c) Wc lc) yx)
  exact ⟨l,hl,lW,x,y,z,Wa,lc,az_rotate w yg gd xd,yx,d,hd,nd,xd⟩

theorem abc_slope_slot_row (w : rw_marked Q e o f M D P)
    (slot : AbcSlopeSlot Q e o W a c l) (lt' : SameRow Q l t) :
    AbcSlopeSlot Q e o W a c t := by
  obtain ⟨x,y,z,Wa,lc,yc,yx,xz⟩ := slot
  exact ⟨x,y,z,Wa,am_move w lc lt' am_refl am_refl,yc,yx,xz⟩

#print axioms AbcSlopeSlot
#print axioms abc_slope_slot
#print axioms abc_slope_slot_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
