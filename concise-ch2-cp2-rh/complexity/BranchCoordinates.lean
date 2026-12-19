import BranchCommon

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Read both coordinates on one point. They recover precisely its row,
    including at the origin. -/
theorem branch_coordinates (w : rw_marked Q e o f M D P)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b) (y : X) :
    SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b := by
  obtain ⟨r,s,xr,xs,read⟩ := ah_coordinates w x
  constructor
  · exact fun h => ⟨ap_compat w xa h am_refl am_refl,ap_compat w xb h am_refl am_refl⟩
  exact fun h => (read y).mpr
    ⟨ap_compat w h.1 am_refl am_refl (ap_unique w xa xr),
     ap_compat w h.2 am_refl am_refl (ap_unique w xb xs)⟩

/-- Keeping the unit contact fixed leaves the entire second coordinate
    free. Every value occurs, and it classifies the contact up to rows. -/
theorem branch_axis (w : rw_marked Q e o f M D P) (ee : Q e e)
    (b : X) (axis : Aligned Q e b) :
    ∃ t, Q e t ∧ ap_value Q e o t f b ∧
      ∀ u, SameRow Q t u ↔ Q e u ∧ ap_value Q e o u f b := by
  obtain ⟨v,bf,_⟩ := am_total w axis f
  obtain ⟨t,ev⟩ := (an_group w).reversible.toProbeSum.total e v
  obtain ⟨te,tf⟩ := ap_coordinates w ev bf am_unit
  refine ⟨t,w.1 _ _ ((branch_entry w ee _ _).mpr te),tf,?_⟩
  intro u
  have read := branch_coordinates w te tf u
  constructor
  · intro h
    obtain ⟨ue,uf⟩ := read.mp h
    exact ⟨w.1 _ _ ((branch_entry w ee _ _).mpr ue),uf⟩
  exact fun h => read.mpr ⟨(branch_entry w ee _ _).mp (w.1 _ _ h.1),h.2⟩

/-- All three outcomes occur already at the same unit. The empty
    intersection uses two inhabited rows. -/
theorem branch_examples (w : rw_marked Q e o f M D P) (ee : Q e e) :
    (∃ n, IntrinsicSum Q e n o ∧ (∃ i, Q n i) ∧ ¬ ∃ t, Q e t ∧ Q n t) ∧
    (∃ x, Q e x ∧ ¬ SameRow Q e x ∧
      ∃ t, Q e t ∧ Q x t ∧ ∀ u, Q e u → Q x u → SameRow Q t u) ∧
    ∃ t u, Q e t ∧ Q e u ∧ ¬ SameRow Q t u := by
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨axis,live⟩ := an_axis w en
  have covered := (ag_classify w n).resolve_left (fun h => live ((am_is_zero w).mp h))
  have miss := (frame_direction.mpr axis).resolve_left
    (fun ne => am_one_live w ((an_fixed w en).mp (am_rev ne)))
  obtain ⟨x,ex,xf,_⟩ := branch_axis w ee e am_unit
  have ef := (ap_coordinates (b:=o) (f:=f) w
    (g.reversible.toProbeSum.zero (ra_origin w) e).2 am_zero_left am_unit).2
  have diff : ¬ SameRow Q e x := fun h =>
    am_one_live w (ap_unique w xf (ap_compat w ef h am_refl am_refl))
  have off : ¬ Contact.A Q e x :=
    fun h => h.elim (fun r => diff (am_rev r)) (fun no => no ⟨e,ee,w.1 _ _ ex⟩)
  exact ⟨⟨n,en,covered,miss⟩,⟨x,ex,diff,branch_single w ee e x off⟩,e,x,ee,ex,diff⟩

#print axioms branch_coordinates
#print axioms branch_axis
#print axioms branch_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
