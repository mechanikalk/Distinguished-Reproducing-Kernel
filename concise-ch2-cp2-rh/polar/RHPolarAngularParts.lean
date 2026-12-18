import RHPolarSpeed
import RHNorm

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
variable {h g A B C U V T : X}


/-- An imaginary scalar is a real multiple of any returned quarter
    turn. The real coordinate is obtained by division by that turn. -/
theorem polar_angular_imaginary (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (zy : am_star Q e o z y) :
    IntrinsicSum Q z y o ↔ ∃ u, am_star Q e o u u ∧ am_mul Q e o i u z := by
  have ri := turn_axis w hi
  obtain ⟨j,rj,ij,_⟩ := am_star_total w ri
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  constructor
  · intro sum
    have ni := fun q => am_one_live w ((am_zero w inv).mpr (.inl q))
    have nj := fun q => am_one_live w ((am_zero w inv).mpr (.inr q))
    obtain ⟨u,ui⟩ := ap_divide w ri (am_star_axis w zy) ni
    have iu := aq_comm w ui ri
    obtain ⟨v,_,uv,_⟩ := am_star_total w (ad_axis w ui)
    obtain ⟨p,ju,_⟩ := am_total w rj u
    obtain ⟨q,jv,_⟩ := am_total w rj v
    have py := an_unique w (ad_right w (an_group w) opp iu ju am_zero_left) sum
    have qy := am_star_congr w (ac_star_product w ij uv iu jv) zy am_refl
    have vu := (am_cancel w nj jv ju).mpr (am_trans qy (am_rev py))
    exact ⟨u,am_star_move w uv am_refl vu,iu⟩
  rintro ⟨u,su,iu⟩
  obtain ⟨p,ju,_⟩ := am_total w rj u
  have py := am_star_congr w (ac_star_product w ij su iu ju) zy am_refl
  exact ad_right w (an_group w) opp iu (am_move w ju am_refl am_refl py) am_zero_left

/-- Halve the trace and remove it. The remainder has zero trace. -/
theorem polar_angular_split (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (rx : Aligned Q e x) :
    ∃ v t h, am_star Q e o v v ∧ am_star Q e o t t ∧
      am_mul Q e o i t h ∧ IntrinsicSum Q v h x := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨y,ry,xy,_⟩ := am_star_total w rx
  obtain ⟨s,sum⟩ := add x y
  obtain ⟨v,rv,vv,_⟩ := polar_half w (an_sum_axis w rx ry sum)
  obtain ⟨b,_,vb,_⟩ := am_star_total w rv
  obtain ⟨c,bb⟩ := add b b
  have ss := ap_star_add w xy (am_star_rev w xy) sum (an_swap w sum)
  have cs := am_star_congr w (ap_star_add w vb vb vv bb) ss am_refl
  have sv := am_star_move w vb am_refl (ri_half_unique w bb vv cs)
  obtain ⟨h,vh⟩ := g.reversible.onto v x
  obtain ⟨k,_,hk,_⟩ := am_star_total w (az_diff_axis w rv rx vh)
  obtain ⟨p,xk⟩ := add x k
  have yh := az_difference w sum vv vh
  have pv := am_star_congr w (ap_star_add w (am_star_rev w xy) hk yh xk) sv am_refl
  have zero := az_difference w ((ag_rows w am_refl am_refl pv).mp xk)
    (g.reversible.toProbeSum.zero (ra_origin w) v).2 vh
  obtain ⟨t,st,it⟩ := (polar_angular_imaginary w hi hk).mp (an_swap w zero)
  exact ⟨v,t,h,sv,st,it,vh⟩

/-- The trace recovers twice the first coordinate regardless of the
    representation of the scalar or the orientation of the turn. -/
theorem polar_angular_double (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (xy : am_star Q e o x y) (sum : IntrinsicSum Q x y s)
    (sv : am_star Q e o v v) (st : am_star Q e o t t)
    (it : am_mul Q e o i t h) (vh : IntrinsicSum Q v h x) :
    IntrinsicSum Q v v s := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,_,hk,_⟩ := am_star_total w (am_closed w it (am_star_axis w st))
  have zero := (polar_angular_imaginary w hi hk).mpr ⟨t,st,it⟩
  obtain ⟨p,vk⟩ := add v k
  have py := am_star_congr w (ap_star_add w sv hk vh vk) xy am_refl
  obtain ⟨q,vv⟩ := add v v
  have qo := raq_medial w vh ((ag_rows w am_refl am_refl py).mp vk) vv zero sum
  exact (ag_rows w am_refl am_refl ((rc_add_zero w am_refl).mp qo)).mp vv

#print axioms polar_angular_imaginary
#print axioms polar_angular_split
#print axioms polar_angular_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
