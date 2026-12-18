import RHGapCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- Sums of nonnegative work and z times nonnegative mass. This is
    bookkeeping for the path calculation, independent of the input test. -/
def WorkCone (Q : X → X → Prop) (e o z b : X) : Prop :=
  ∃ a m p, ro_real_square Q e o a ∧ ro_real_square Q e o m ∧
    am_mul Q e o z m p ∧ IntrinsicSum Q a p b

theorem gap_work (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pa : ro_real_square Q e o a) : WorkCone Q e o z a :=
  ⟨a,o,o,pa,ro_zero,am_zero_right w rz,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2⟩

theorem gap_mass (w : rw_marked Q e o f M D P)
    (pm : ro_real_square Q e o m) (zm : am_mul Q e o z m p) : WorkCone Q e o z p :=
  ⟨o,m,p,ro_zero,pm,zm,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1⟩

theorem gap_add (w : rw_marked Q e o f M D P) (hx : WorkCone Q e o z x)
    (hy : WorkCone Q e o z y) (xy : IntrinsicSum Q x y b) : WorkCone Q e o z b := by
  obtain ⟨a,m,p,pa,pm,zm,ap⟩ := hx
  obtain ⟨c,n,q,pc,pn,zn,cq⟩ := hy
  have g := an_group w
  obtain ⟨A,ac⟩ := g.reversible.toProbeSum.total a c
  obtain ⟨B,mn⟩ := g.reversible.toProbeSum.total m n
  obtain ⟨C,zB,_⟩ := am_total w (ad_axis w zm) B
  exact ⟨A,B,C,ro_add w pa pc ac,ro_add w pm pn mn,zB,
    raq_medial w ap cq ac (ag_distrib w mn zm zn zB) xy⟩

theorem gap_scale (w : rw_marked Q e o f M D P) (pn : ro_real_square Q e o n)
    (hx : WorkCone Q e o z x) (nx : am_mul Q e o n x y) : WorkCone Q e o z y := by
  obtain ⟨a,m,p,pa,pm,zm,ap⟩ := hx
  have rn := ad_axis w nx
  obtain ⟨A,na,_⟩ := am_total w rn a
  obtain ⟨B,nm,_⟩ := am_total w rn m
  obtain ⟨C,np,_⟩ := am_total w rn p
  exact ⟨A,B,C,ro_product w pn pa na,ro_product w pn pm nm,packet_commute w nm zm np,
    ag_distrib w ap na np nx⟩

theorem gap_divide (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (hy : WorkCone Q e o z y) (nx : am_mul Q e o n x y) : WorkCone Q e o z x := by
  obtain ⟨i,ri,_,_,ni,_,_,_⟩ := am_inverse w (ad_axis w nx) pn.2
  have pc := ro_quot w pn.1 (ro_unit w).1 pn.2 (am_reverse w ni)
  obtain ⟨u,iy,_⟩ := am_total w ri y
  have ux := am_congr w (am_compose w (am_reverse w ni) nx iy) am_one_left am_refl am_refl
  exact gap_scale w pc hy (am_move w iy am_refl am_refl ux)

#print axioms WorkCone
#print axioms gap_work
#print axioms gap_mass
#print axioms gap_add
#print axioms gap_scale
#print axioms gap_divide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
