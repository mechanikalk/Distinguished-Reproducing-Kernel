import BCvFactor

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}


/-- The restriction to one line, evaluated at x in nested form. -/
def BCvRay (Q : X → X → Prop) (e o p u v n x : X) : Prop :=
  ∃ j k l h, am_mul Q e o u x j ∧ IntrinsicSum Q j v k ∧
    am_mul Q e o k x l ∧ IntrinsicSum Q l n h ∧ BVNull Q e o p h

/-- Subtract the two line readings. The common constant disappears
    and the remaining factor after the gap is u x + v + u y. -/
theorem bcv_ray_gap (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hu : Whole Q e o u) (hv : Whole Q e o v)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (ne : ¬ SameRow Q x y)
    (ux : am_mul Q e o u x j) (jv : IntrinsicSum Q j v k)
    (kx : am_mul Q e o k x l) (ln : IntrinsicSum Q l n h)
    (nh : BVNull Q e o p h) (right : BCvRay Q e o p u v n y)
    (uy : am_mul Q e o u y a) (ka : IntrinsicSum Q k a t) : BVNull Q e o p t := by
  obtain ⟨b,c,d,r,ub,bv,cy,dn,nr⟩ := right
  have av := (ag_rows w (am_congr w ub uy am_refl am_refl) am_refl am_refl).mp bv
  have grp := an_group w
  obtain ⟨g,xg⟩ := grp.reversible.onto x y
  have rg := az_diff_axis w (cd_axis w hx) (cd_axis w hy) xg
  have ru := ad_axis w ux
  have rk := ad_axis w kx
  obtain ⟨f',ug,_⟩ := am_total w ru g
  have kf := bp_swap w (ag_distrib w xg ux ug uy) av jv
  obtain ⟨t₁,kg,_⟩ := am_total w rk g
  obtain ⟨t₂,ga,_⟩ := am_total w rg a
  obtain ⟨t₃,ky,_⟩ := am_total w rk y
  obtain ⟨t₄,gt,_⟩ := am_total w rg t
  have fy := am_compose w (aq_comm w ug rg) uy ga
  have lt := az_rotate w (ag_distrib w xg kx kg ky)
    (ag_distrib w ka (aq_comm w kg rg) ga gt)
    (ad_right w grp kf ky fy cy)
  have ht := whole_add w (whole_add w (whole_mul w hu (.inl hx) ux) hv jv)
    (whole_mul w hu (.inl hy) uy) ka
  exact bcv_cancel_gap w hp hx hy xp yp ne xg ht gt
    (bv_null_diff w hp nh nr (bp_swap w lt dn ln))

/-- Three distinct roots make all three coefficients vanish at p. -/
theorem bcv_ray_three (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hu : Whole Q e o u) (hv : Whole Q e o v)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (first : BCvRay Q e o p u v n x) (second : BCvRay Q e o p u v n y)
    (third : BCvRay Q e o p u v n z)
    (xy : ¬ SameRow Q x y) (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z) :
    BVNull Q e o p u ∧ BVNull Q e o p v ∧ BVNull Q e o p n := by
  obtain ⟨j,k,l,h,ux,jv,kx,ln,nh⟩ := first
  have grp := an_group w
  have ru := ad_axis w ux
  obtain ⟨a,uy,_⟩ := am_total w ru y
  obtain ⟨b,uz,_⟩ := am_total w ru z
  obtain ⟨c,ka⟩ := grp.reversible.toProbeSum.total k a
  obtain ⟨d,kb⟩ := grp.reversible.toProbeSum.total k b
  have nc := bcv_ray_gap w hp hu hv hx hy xp yp xy ux jv kx ln nh second uy ka
  have nd := bcv_ray_gap w hp hu hv hx hz xp zp xz ux jv kx ln nh third uz kb
  obtain ⟨g,yg⟩ := grp.reversible.onto y z
  obtain ⟨r,ug,_⟩ := am_total w ru g
  have nr := bv_null_diff w hp nc nd (defect_assoc w ka (ag_distrib w yg uy ug uz) kb)
  have nu := bcv_cancel_gap w hp hy hz yp zp yz yg hu
    (aq_comm w ug (az_diff_axis w (cd_axis w hy) (cd_axis w hz) yg)) nr
  have nj := bv_null_scale w (.inl hx) nu (aq_comm w ux (cd_axis w hx))
  have na := bv_null_scale w (.inl hy) nu (aq_comm w uy (cd_axis w hy))
  have nk := bv_null_diff w hp na nc (an_swap w ka)
  have nl := bv_null_scale w (.inl hx) nk (aq_comm w kx (cd_axis w hx))
  exact ⟨nu,bv_null_diff w hp nj nk jv,bv_null_diff w hp nl nh ln⟩

#print axioms BCvRay
#print axioms bcv_ray_gap
#print axioms bcv_ray_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
