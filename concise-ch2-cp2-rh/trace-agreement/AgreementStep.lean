import RHColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

/-! The two columns start at (e,e) and (o,e) as in RHColumns.
    Every difference is expressed by an addition on the original rows. -/

/-- Difference columns obey exactly the same transfer as the columns. -/
theorem gap_transport (w : rw_marked Q e o f M D₀ P)
    (left : NormStep Q e o z n U H A B)
    (right : NormStep Q e o z n V G C D)
    (du : IntrinsicSum Q V u U) (dh : IntrinsicSum Q G h H)
    (gap : NormStep Q e o z n u h x j) :
    IntrinsicSum Q C x A ∧ IntrinsicSum Q D j B := by
  obtain ⟨_,_,zu,hb,nu,ua⟩ := left
  obtain ⟨_,_,zv,gd,nv,vc⟩ := right
  obtain ⟨_,_,zd,hj,nd,dx⟩ := gap
  have flux := raq_medial w dh (ag_distrib w du zv zd zu) gd hj hb
  exact ⟨raq_medial w (ag_distrib w du nv nd nu) flux vc dx ua,flux⟩

/-- In the RH basis the trace is u - v + g. Its equality on two
    readings means that their column differences satisfy u + g = v. -/
theorem gap_trace (w : rw_marked Q e o f M D₀ P)
    (lft : Diagonal Q U V G T) (rgt : Diagonal Q A C D R)
    (du : IntrinsicSum Q A u U) (dv : IntrinsicSum Q C v V)
    (dg : IntrinsicSum Q D g G) :
    SameRow Q T R ↔ IntrinsicSum Q u g v := by
  obtain ⟨d,dg₁,td⟩ := lft
  obtain ⟨b,bd,rb⟩ := rgt
  have group := an_group w
  obtain ⟨k,bk⟩ := group.reversible.onto b d
  obtain ⟨j,kj⟩ := group.reversible.toProbeSum.total k g
  have jv := group.cancel (raq_medial w bk dg bd kj dg₁) dv am_refl
  have kg := (ag_rows w am_refl am_refl jv).mp kj
  constructor
  · intro tr
    have ru := (ag_rows w tr am_refl am_refl).mp td
    have ku := group.cancel bk (an_swap w (az_difference w du ru rb)) am_refl
    exact (ag_rows w ku am_refl am_refl).mp kg
  · intro ug
    have ku := group.cancel (an_swap w kg) (an_swap w ug) am_refl
    have bu := (ag_rows w am_refl ku am_refl).mp bk
    exact group.cancel (an_swap w td) (an_swap w (az_rotate w rb bu du)) am_refl

/-- Equality before and after a step reduces to j = n g, where
    j = h + z u is independent of the label n. -/
theorem gap_next (w : rw_marked Q e o f M D₀ P)
    (old : IntrinsicSum Q u g v)
    (one : NormStep Q e o z n u h x j)
    (two : NormStep Q e o z n v g y k) :
    IntrinsicSum Q x k y ↔ am_mul Q e o n g j := by
  obtain ⟨_,_,_,_,nu,uj⟩ := one
  obtain ⟨_,_,_,_,nv,vk⟩ := two
  obtain ⟨_,ng,_⟩ := am_total w (ad_axis w nu) g
  have a := ag_distrib w old nu ng nv
  constructor
  · intro xk
    have ux := (an_group w).cancel (an_swap w vk) (an_swap w xk) am_refl
    exact am_move w ng am_refl am_refl ((an_group w).cancel a uj ux)
  · intro m
    exact (ag_rows w ((an_group w).single (ag_distrib w old nu m nv) uj) am_refl am_refl).mp vk

/-- Two successive agreements imply the next one under the same
    norm. Changing the norm to m works exactly when k is killed by m−n. -/
theorem gap_switch (w : rw_marked Q e o f M D₀ P)
    (old : IntrinsicSum Q u g v)
    (one : NormStep Q e o z n u h x j)
    (two : NormStep Q e o z n v g y k)
    (now : IntrinsicSum Q x k y)
    (three : NormStep Q e o z m x j p q)
    (four : NormStep Q e o z m y k r s) :
    am_mul Q e o n k q ∧ (IntrinsicSum Q p s r ↔ am_mul Q e o m k q) := by
  refine ⟨?_,gap_next w now three four⟩
  have ng := (gap_next w old one two).mp now
  obtain ⟨_,_,_,_,nu,uj⟩ := one
  obtain ⟨_,_,zv,gk,nv,_⟩ := two
  obtain ⟨_,_,zx,jq,_,_⟩ := three
  have nx := am_move w nv am_refl am_refl ((an_group w).single (ag_distrib w old nu ng nv) uj)
  obtain ⟨_,nk,_⟩ := am_total w (ad_axis w nu) k
  exact am_move w nk am_refl am_refl
    ((an_group w).single (ag_distrib w gk ng (packet_commute w zv nx zx) nk) jq)

#print axioms gap_transport
#print axioms gap_trace
#print axioms gap_next
#print axioms gap_switch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
