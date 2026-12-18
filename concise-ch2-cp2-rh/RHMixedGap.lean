import RHLocalFactor
import RHNormScale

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

variable {A B J N T : X}

/-- If a+u and b+v are the two local coefficients then
    T + (a-b)(u-v) = ab + uv, with T + (au+bv) = (a+u)(b+v). -/
theorem mixed_gap (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u)
    (au : am_mul Q e o a u n) (bv : am_mul Q e o b v m)
    (left : IntrinsicSum Q a u A) (right : IntrinsicSum Q b v B)
    (AB : am_mul Q e o A B J) (nm : IntrinsicSum Q n m N) (trace : IntrinsicSum Q T N J)
    (ab : am_mul Q e o a b p) (uv : am_mul Q e o u v q) (pq : IntrinsicSum Q p q c)
    (bx : IntrinsicSum Q b x a) (vy : IntrinsicSum Q v y u) (xy : am_mul Q e o x y d) :
    IntrinsicSum Q T d c := by
  have g := an_group w
  have ra := ad_axis w au
  have rb := ad_axis w bv
  have rx := ad_axis w xy
  obtain ⟨r,av,_⟩ := am_total w ra v
  obtain ⟨s,ub,_⟩ := am_total w ru b
  obtain ⟨_,aB,_⟩ := am_total w ra B
  obtain ⟨_,uB,_⟩ := am_total w ru B
  obtain ⟨z,rs⟩ := g.reversible.toProbeSum.total r s
  have cz := raq_medial w (ag_distrib w right ab av aB) (ag_distrib w (an_swap w right) uv
    ub uB) pq rs (ad_right w g left aB uB AB)
  obtain ⟨l,xv,_⟩ := am_total w rx v
  obtain ⟨k,xu,_⟩ := am_total w rx u
  have ml := ad_right w g bx bv xv av
  have ld := ag_distrib w vy xv xy xu
  have sk := ad_right w g bx (aq_comm w ub rb) xu au
  obtain ⟨i,sl⟩ := g.reversible.toProbeSum.total s l
  have im := defect_assoc w sl (an_swap w ml) (an_swap w rs)
  have id' := defect_assoc w sl ld sk
  have zd := defect_assoc w (an_swap w im) id' (an_swap w nm)
  obtain ⟨h,dt⟩ := g.reversible.toProbeSum.total d T
  have zh := az_rotate w zd dt (an_swap w trace)
  have hc := g.cancel zh (an_swap w cz) am_refl
  exact (ag_rows w am_refl am_refl hc).mp (an_swap w dt)

/-- The trace from multiplying the two chosen roots and their adjoints
    exceeds the two-step companion trace by a norm. -/
def TraceGap (Q : X → X → Prop) (e o a u b v T : X) : Prop :=
  ∃ p q c x d, am_mul Q e o a b p ∧ am_mul Q e o u v q ∧ am_star Q e o p q ∧
    IntrinsicSum Q p q c ∧ IntrinsicSum Q b x a ∧ NormAt Q e o x d ∧
    IntrinsicSum Q T d c ∧ (SameRow Q T c ↔ SameRow Q a b) ∧
    ((¬ SameRow Q a b) → ro_positive Q e o d)

/-- Adjoint pairs turn the product of differences into a norm. -/
theorem adjoint_gap (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a u) (sb : am_star Q e o b v)
    (au : am_mul Q e o a u n) (bv : am_mul Q e o b v m)
    (left : IntrinsicSum Q a u A) (right : IntrinsicSum Q b v B)
    (AB : am_mul Q e o A B J) (nm : IntrinsicSum Q n m N) (trace : IntrinsicSum Q T N J) :
    TraceGap Q e o a u b v T := by
  have g := an_group w
  have ru := am_star_axis w (am_star_rev w sa)
  obtain ⟨p,ab,_⟩ := am_total w (ad_axis w au) b
  obtain ⟨q,uv,_⟩ := am_total w ru v
  obtain ⟨c,pq⟩ := g.reversible.toProbeSum.total p q
  obtain ⟨x,bx⟩ := g.reversible.onto b a
  have rx := az_diff_axis w (ad_axis w bv) (ad_axis w au) bx
  obtain ⟨y,_,sx,_,_⟩ := am_star_total w rx
  obtain ⟨l,vl⟩ := g.reversible.toProbeSum.total v y
  have lu := am_star_congr w (ap_star_add w sb sx bx vl) sa am_refl
  have vy := (ag_rows w am_refl am_refl lu).mp vl
  obtain ⟨d,xy,_⟩ := am_total w rx y
  have norm : NormAt Q e o x d := ⟨y,sx,xy⟩
  have gap := mixed_gap w ru au bv left right AB nm trace ab uv pq bx vy xy
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have xa : SameRow Q x o ↔ SameRow Q a b :=
    ⟨fun xo => am_rev ((rc_add_zero w xo).mp bx),fun same => g.cancel bx (zero b).2 same⟩
  have tc : SameRow Q T c ↔ SameRow Q d o :=
    ⟨fun same => g.cancel gap (zero T).2 (am_rev same),fun h => (rc_add_zero w h).mp gap⟩
  exact ⟨p,q,c,x,d,ab,uv,ac_star_product w sa sb ab uv,pq,bx,norm,gap,
    tc.trans ((norm_zero w norm).trans xa),fun ne => endpoint_positive w (fun h => ne (xa.mp h)) norm⟩

#print axioms mixed_gap
#print axioms adjoint_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
