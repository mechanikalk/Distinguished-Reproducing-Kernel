import BPCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m d n x y u v : X}

/-- Taking the gap of two actual readings removes both the horizontal
    translation and the common intercept, even on a vertical pair. -/
theorem bp_line_gap (w : rw_marked Q e o f M D P)
    (left : BPLineAt Q e o n m d x y) (right : BPLineAt Q e o n m d u v)
    (xa : IntrinsicSum Q x a u) (yb : IntrinsicSum Q y b v) :
    am_mul Q e o m a b := by
  obtain ⟨_,_,xr,mr,gd⟩ := left
  obtain ⟨_,_,us,ms,hd⟩ := right
  have rs := bp_sum w (an_swap w xr) (an_swap w us) xa
  obtain ⟨_,ma,_⟩ := am_total w (ad_axis w mr) a
  have gh := ag_distrib w rs mr ma ms
  have gap := bp_sum w (an_swap w gd) (an_swap w hd) gh
  exact am_move w ma am_refl am_refl ((an_group w).cancel gap yb am_refl)

/-- Distinct abscissas determine a unique slope and translated intercept
    by rows. Only the construction uses rationality of the input rows.
    Competing readings need no rationality premise. -/
theorem bp_slope (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (ru : ZRational Q e o u) (rv : ZRational Q e o v) (ne : ¬ SameRow Q x u) :
    ∃ m d, ZRational Q e o m ∧ ZRational Q e o d ∧
      BPLineAt Q e o n m d x y ∧ BPLineAt Q e o n m d u v ∧
      ∀ p q, BPLineAt Q e o n p q x y → BPLineAt Q e o n p q u v →
        SameRow Q m p ∧ SameRow Q d q := by
  have grp := an_group w
  obtain ⟨a,xa⟩ := grp.reversible.onto x u
  obtain ⟨b,yb⟩ := grp.reversible.onto y v
  have ra := zr_sub w ru rx xa
  have rb := zr_sub w rv ry yb
  have na : ¬ SameRow Q a o := fun ao => ne ((rc_add_zero w ao).mp xa)
  obtain ⟨m,ma⟩ := ap_divide w (zr_axis w ra) (zr_axis w rb) na
  have rm := bp_div w ra rb na (aq_comm w ma (zr_axis w ra))
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  obtain ⟨s,us⟩ := grp.reversible.toProbeSum.total u n
  obtain ⟨g,mr,_⟩ := am_total w (ad_axis w ma) r
  obtain ⟨h,ms,_⟩ := am_total w (ad_axis w ma) s
  obtain ⟨d,gd⟩ := grp.reversible.onto g y
  have rd := zr_sub w ry (zr_mul w rm (zr_add w rx rn xr) mr) gd
  have rs := bp_sum w (an_swap w xr) (an_swap w us) xa
  have hd := bp_swap w gd yb (ag_distrib w rs mr ma ms)
  refine ⟨m,d,rm,rd,⟨r,g,xr,mr,gd⟩,⟨s,h,us,ms,hd⟩,?_⟩
  intro p q left right
  have mp := ho_cancel w na ma (bp_line_gap w left right xa yb)
  obtain ⟨_,_,xr',pr,eq⟩ := left
  have same := am_congr w mr pr mp (grp.single xr xr')
  exact ⟨mp,grp.cancel ((ag_rows w same am_refl am_refl).mp gd) eq am_refl⟩

#print axioms bp_line_gap
#print axioms bp_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
