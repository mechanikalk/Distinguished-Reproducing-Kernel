import RHRadiusSmall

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
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A strict radial inequality survives a sufficiently small perturbation.
    Split the slack into four parts, two for N(x) and the mixed term and
    two for a positive lower bound on the normalized trace. -/
theorem radius_window (w : rw_marked Q e o f M D P)
    (dn : NormAt Q e o d n) (ng : ro_less Q e o n g) :
    ∃ k, ro_positive Q e o k ∧ ∀ x u r v, IntrinsicSum Q d x u →
      NormAt Q e o x r → NormAt Q e o u v → ro_less Q e o r k →
        ∃ p s, IntrinsicSum Q v k p ∧ IntrinsicSum Q p s g ∧ ro_real_square Q e o s := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨l,pl,nl⟩ := ng
  obtain ⟨m,pm,mm,_⟩ := shell_tolerance w pl
  obtain ⟨j,pj,jj,_⟩ := shell_tolerance w pm
  obtain ⟨y,py,mixed⟩ := radius_mixed w dn pj
  obtain ⟨k,a,b,pk,pa,pb,ka,kb⟩ := gap_min w py pj
  refine ⟨k,pk,?_⟩
  intro x u r v dx xr uv lt
  obtain ⟨q,A,nr,aq,t,pt,qt⟩ := mixed x u r v dx xr uv (gap_raise w pa ka lt)
  obtain ⟨s,ps,rs⟩ := gap_raise w pb kb lt
  obtain ⟨h,st⟩ := total s t
  obtain ⟨C,rq⟩ := total r q
  have ch := raq_medial w rs qt rq st jj
  obtain ⟨B,nm⟩ := total n m
  have vg := defect_assoc w (az_rotate w nr rq aq) ch nm
  have bg := defect_assoc w nm mm nl
  obtain ⟨T,bj⟩ := total b j
  have kt := az_rotate w kb bj jj
  obtain ⟨p,vk⟩ := total v k
  obtain ⟨S',ht⟩ := total h T
  exact ⟨p,S',vk,raq_medial w vg kt vk ht bg,
    ro_add w (ro_add w ps.1 pt.1 st) (ro_add w pb pj.1 bj) ht⟩

#print axioms radius_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
