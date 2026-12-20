import QuatConjugate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d u v x y z n r s : X}

theorem quat_norm_axes (w : rw_marked Q e o f M D P) (h : QuatNorm Q e o a b n) :
    Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,⟨_,ai,_⟩,⟨_,bj,_⟩,_⟩ := h
  exact ⟨am_star_axis w ai,am_star_axis w bj⟩

/-- For every input, its alternating direction has the same diagonal
    reading and is orthogonal to it. Thus the two contributions to the
    output diagonal add with no cross terms. -/
theorem quat_act_norm (w : rw_marked Q e o f M D P)
    (h : QuatNorm Q e o a b n) (xy : QuatAct Q e o f a b x y)
    (xx : ap_value Q e o x x r) (nr : am_mul Q e o n r s) :
    ap_value Q e o y y s := by
  obtain ⟨p,q,⟨i,ai,ap⟩,⟨j,bj,bq⟩,pq⟩ := h
  obtain ⟨t,u,v,xt,au,bv,uv⟩ := xy
  obtain ⟨m,tx,xm⟩ := hs_section_dual w xt x
  have tt := ap_compat w (xt tx) am_refl am_refl (ap_unique w xm xx)
  have perp := xt (wa_self w x)
  have cross := ah_right w (ap_linear w perp au (am_zero_right w (ad_axis w au)))
    bj bv am_zero_left
  obtain ⟨l,pr,_⟩ := am_total w (am_closed w ap (am_star_axis w (am_star_rev w ai))) r
  obtain ⟨k,qr,_⟩ := am_total w (am_closed w bq (am_star_axis w (am_star_rev w bj))) r
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have yu := ap_add w (aq_norm w xx au ai ap pr) (ap_swap w cross am_star_zero) uv (zero l).2
  have yv := ap_add w cross (aq_norm w tt bv bj bq qr) uv (zero k).1
  exact ah_add_right w yu yv uv (ad_right w g pq pr qr nr)

/-- Read the diagonal at the unit after the two actions, and again
    after the action of their product. -/
theorem quat_norm_product (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v) (h : QuatNorm Q e o a b x)
    (j : QuatNorm Q e o c d y) (k : QuatNorm Q e o u v z) :
    am_mul Q e o x y z := by
  obtain ⟨ra,rb⟩ := quat_norm_axes w h
  obtain ⟨rc,rd⟩ := quat_norm_axes w j
  obtain ⟨l,el⟩ := quat_act_total w rc rd e
  obtain ⟨m,lm⟩ := quat_act_total w ra rb l
  obtain ⟨t,xy,_⟩ := am_total w (am_star_axis w (quat_norm_fixed w h)) y
  have ee := ap_scalar w am_unit
  have ll := quat_act_norm w j el ee (am_one_right w (am_star_axis w (quat_norm_fixed w j)))
  have mt := quat_act_norm w h lm ll xy
  have mz := quat_act_norm w k (quat_compose w p el lm) ee
    (am_one_right w (am_star_axis w (quat_norm_fixed w k)))
  exact am_move w xy am_refl am_refl (ap_unique w mt mz)

#print axioms quat_norm_axes
#print axioms quat_act_norm
#print axioms quat_norm_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
