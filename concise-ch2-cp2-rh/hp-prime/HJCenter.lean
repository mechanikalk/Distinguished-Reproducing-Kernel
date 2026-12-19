import HJCompare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- The recovered unit fixes the scale of a half. -/
theorem hj_half (w : rw_marked Q e o f M D P) (rh : Aligned Q e h) :
    ∃ v, Aligned Q e v ∧ IntrinsicSum Q v v h ∧
      ∀ u, IntrinsicSum Q u u h → SameRow Q u v := by
  obtain ⟨b,rb,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨c,rc,_,_,bc,_,_,_⟩ := am_inverse w rb (ri_two_live w ee)
  obtain ⟨v,cv,_⟩ := am_total w rc h
  obtain ⟨_,bv,_⟩ := am_total w rb v
  have eq := am_congr w (am_compose w bc cv bv) am_one_left am_refl am_refl
  have vv := (ri_double w ee).mp (am_move w bv am_refl am_refl eq)
  exact ⟨v,am_closed w cv rh,vv,fun _ uu => ri_half_unique w uu vv am_refl⟩

/-- Place a signed value over the center. The half-ordinate v satisfies
    s = c + i v and s minus its adjoint is the original d. -/
theorem hj_center (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ih : am_mul Q e o i h d) (real : am_star Q e o h h) :
    ∃ c v t s a, IntrinsicSum Q c c e ∧ IntrinsicSum Q v v h ∧
      am_star Q e o v v ∧ am_mul Q e o i v t ∧ IntrinsicSum Q c t s ∧
      Aligned Q e s ∧ am_star Q e o s a ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      ∀ u, IntrinsicSum Q u u h → SameRow Q u v := by
  obtain ⟨c,rc,cc,_⟩ := hj_half w am_unit
  obtain ⟨v,rv,vv,uniq⟩ := hj_half w (am_star_axis w real)
  have vs := (real_double w rv vv).mp real
  have cs := (real_double w rc cc).mp am_star_one
  obtain ⟨j,rj,ij,_,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨t,it,_⟩ := am_total w (turn_axis w hi) v
  obtain ⟨u,ju,_⟩ := am_total w rj v
  have tu := ad_right w (an_group w) (turn_star w hi ij).1 it ju am_zero_left
  obtain ⟨s,rs,ct,_⟩ := ah_sum w rc (am_closed w it rv)
  obtain ⟨a,ca⟩ := (an_group w).reversible.toProbeSum.total c u
  have sa := raq_medial w cc tu ct ca ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  obtain ⟨_,ed⟩ := (an_group w).reversible.toProbeSum.total e d
  have ss := raq_medial w cc (ag_distrib w vv it it ih) ct ct ed
  exact ⟨c,v,t,s,a,cc,vv,vs,it,ct,rs,ap_star_add w cs (ac_star_product w ij vs it ju) ct ca,
    sa,an_swap w (az_difference w ed ss sa),uniq⟩

#print axioms hj_half
#print axioms hj_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
