import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f x y u v : X}

/-- Add the transverse coordinate to the first coordinate. -/
def cr_move (Q : X → X → Prop) (e o f x u : X) : Prop :=
  ∃ b, ap_value Q e o x f b ∧ IntrinsicSum Q b x u

/-- Read both arguments after the same shear. -/
def cr_pull (Q : X → X → Prop) (e o f x y : X) : Prop :=
  ∃ u v, cr_move Q e o f x u ∧ cr_move Q e o f y v ∧ Q u v

theorem cr_axis_zero (w : rw_marked Q e o f M D P) (axis : Aligned Q e x) :
    ap_value Q e o x f o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (ap_coordinates w (zero x).2 am_zero_left axis).2

theorem cr_fixed (w : rw_marked Q e o f M D P) (axis : Aligned Q e x) :
    cr_move Q e o f x x :=
  ⟨o,cr_axis_zero w axis,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩

theorem cr_unique (w : rw_marked Q e o f M D P)
    (hx : cr_move Q e o f x u) (hy : cr_move Q e o f x v) : SameRow Q u v := by
  obtain ⟨a,xa,ax⟩ := hx
  obtain ⟨b,xb,bx⟩ := hy
  exact (an_group w).single ((ag_rows w (ap_unique w xa xb) am_refl am_refl).mp ax) bx

theorem cr_inj (w : rw_marked Q e o f M D P)
    (hx : cr_move Q e o f x u) (hy : cr_move Q e o f y v)
    (same : SameRow Q u v) : SameRow Q x y := by
  obtain ⟨a,xa,ax⟩ := hx
  obtain ⟨b,yb,by'⟩ := hy
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ua := ap_add w (cr_axis_zero w xa.1) xa ax (zero a).1
  have vb := ap_add w (cr_axis_zero w yb.1) yb by' (zero b).1
  have ab := ap_unique w (ap_compat w ua same am_refl am_refl) vb
  exact (an_group w).cancel ((ag_rows w ab am_refl am_refl).mp ax) by' same

/-- The shear covers every row in both directions, including duplicate names. -/
theorem cr_bridge (w : rw_marked Q e o f M D P) :
    Bridge (cr_pull Q e o f) Q (cr_move Q e o f) := by
  have g := an_group w
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,xa,_⟩ := ap_total w x f
    obtain ⟨u,ax⟩ := g.reversible.toProbeSum.total a x
    exact ⟨u,a,xa,ax⟩
  · intro u
    obtain ⟨a,ua,_⟩ := ap_total w u f
    obtain ⟨x,ax⟩ := g.reversible.onto a u
    obtain ⟨b,xb,_⟩ := ap_total w x f
    have ub := ap_add w (cr_axis_zero w ua.1) xb ax (g.reversible.toProbeSum.zero g.origin b).1
    exact ⟨x,a,ap_compat w xb am_refl am_refl (ap_unique w ub ua),ax⟩
  intro x y u v hx hy
  refine ⟨?_,fun hit => ⟨u,v,hx,hy,hit⟩⟩
  rintro ⟨p,q,xp,yq,hit⟩
  exact ((dc_rows w.1).edge (cr_unique w xp hx) (cr_unique w yq hy)).mp hit

/-- The original transverse unit acquires a contact with the fixed unit. -/
theorem cr_diff (w : rw_marked Q e o f M D P) (ee : Q e e) :
    ¬ Q f e ∧ cr_pull Q e o f f e := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨fe,ff⟩ := ap_coordinates w (zero f).1 am_one_left (am_null w)
  obtain ⟨u,ef⟩ := g.reversible.toProbeSum.total e f
  have ue := (ap_coordinates w ef am_one_left am_unit).1
  exact ⟨fun hit => g.origin e ((ap_contact fe).mp hit),
    u,e,⟨e,ff,ef⟩,cr_fixed w am_unit,(ap_contact ue).mpr ee⟩

#print axioms cr_move
#print axioms cr_pull
#print axioms cr_axis_zero
#print axioms cr_fixed
#print axioms cr_unique
#print axioms cr_inj
#print axioms cr_bridge
#print axioms cr_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
