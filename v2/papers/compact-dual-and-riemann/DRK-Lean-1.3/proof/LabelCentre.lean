import LabelStabilizer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- A test for the centre of the pairing set. The translates 1+W and
a+W cannot both be invariant under cube roots of unity unless a=1.
This replaces summation over distinct row representatives. -/
theorem label_centre (w : rw_marked Q e o f M D P) {a k b : X}
    (ra : Aligned Q e a) (wb : LabelCoefficients Q e o k b)
    (act : ∀ r x y u v, hs_cube Q e o r e → LabelCoefficients Q e o k x →
      IntrinsicSum Q a x u → IntrinsicSum Q a y v → am_mul Q e o r u v →
        LabelCoefficients Q e o k y) : SameRow Q a e := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,en⟩ := g.reversible.onto e o
  obtain ⟨r,ur⟩ := g.reversible.onto u o
  have nn := sign_unit w en
  have nc : hs_cube Q e o n n := ⟨e,nn,am_one_right w (an_axis w en).1⟩
  have cr := hs_cube_product w nc (sixth_cube w pair en) (sign_mul w en ur) nn
  have rr := (cube_input w cr).1
  have ne : ¬ SameRow Q r e := fun re =>
    (sixth_not_unit w pair).2 ((ag_rows w re am_refl am_refl).mp (an_swap w ur))
  obtain ⟨d,ed⟩ := g.reversible.onto e a
  have rd := az_diff_axis w am_unit ra ed
  obtain ⟨j,rj,_⟩ := am_total w rr d
  obtain ⟨c,dc⟩ := g.reversible.onto d j
  have rc := az_diff_axis w rd (am_closed w rj rd) dc
  suffices co : SameRow Q c o by
    rcases ro_cases w d with do'|nd
    · exact am_rev ((rc_add_zero w do').mp ed)
    exact False.elim (ne ((am_cancel w nd (aq_comm w rj rd) (am_one_right w rd)).mpr
      (am_rev ((rc_add_zero w co).mp dc))))
  apply label_translation w wb rc
  intro x wx
  obtain ⟨m,ex⟩ := add e x
  have cr' := cr
  obtain ⟨s,rs,se⟩ := cr'
  have cs := hs_cube_product w cr cr rs am_one_left
  obtain ⟨l,sl,_⟩ := am_total w (cube_input w cs).1 m
  obtain ⟨h,eh⟩ := g.reversible.onto e l
  have wh := label_rotate w wx cs ex eh sl
  obtain ⟨z,rz,_⟩ := am_total w rr l
  have rm := am_move w rz am_refl am_refl (am_rev (am_assoc w se sl am_one_left rz))
  obtain ⟨p,ld⟩ := add l d
  have ah := an_swap w (az_rotate w (an_swap w eh) ed ld)
  obtain ⟨q,rp,_⟩ := am_total w rr p
  obtain ⟨y,xy⟩ := add x c
  have ay := raq_medial w ex dc ed xy (ag_distrib w ld rm rj rp)
  exact ⟨y,xy,act r h y p q cr wh ah ay rp⟩

#print axioms label_centre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
