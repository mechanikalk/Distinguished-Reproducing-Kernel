import ParticleEdges

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d k p r t v x y z I J N U V W : X}

/-- Sum the forms of the three successive exchanges on the same
    two profiles. Each interior reading enters both neighboring edges. -/
def ExchangeFormSum (Q : X → X → Prop) (e o r t k U a b c d I J N W z : X) : Prop :=
  ∃ x y v p, ExchangeForm Q e o e r U t a b I J x ∧
    ExchangeForm Q e o r t U k b c J N y ∧ ExchangeForm Q e o t k k t c d N W v ∧
    IntrinsicSum Q x y p ∧ IntrinsicSum Q p v z

theorem particle_form_sum_rows (w : rw_marked Q e o f M D₀ P)
    (left : ∀ u, ExchangeForm Q e o e r U t a b I J u ↔ SameRow Q u x)
    (middle : ∀ u, ExchangeForm Q e o r t U k b c J N u ↔ SameRow Q u y)
    (right : ∀ u, ExchangeForm Q e o t k k t c d N W u ↔ SameRow Q u v)
    (xy : IntrinsicSum Q x y p) (pv : IntrinsicSum Q p v z) :
    ∀ u, ExchangeFormSum Q e o r t k U a b c d I J N W u ↔ SameRow Q u z := by
  intro u
  constructor
  · rintro ⟨i,j,l,_,hi,hj,hl,ij,pl⟩
    have ix := (left i).mp hi
    have jy := (middle j).mp hj
    have lv := (right l).mp hl
    have pp := (an_group w).single ((ag_rows w ix jy am_refl).mp ij) xy
    exact (an_group w).single ((ag_rows w pp lv am_refl).mp pl) pv
  intro uz
  exact ⟨x,y,v,p,(left x).mpr am_refl,(middle y).mpr am_refl,(right v).mpr am_refl,
    xy,(ag_rows w am_refl am_refl uz).mpr pv⟩

/-- Interchanging the profiles conjugates the entire measured sum. -/
theorem particle_form_sum (w : rw_marked Q e o f M D₀ P)
    (first : ReportEdge Q e o e r U t U) (second : ReportEdge Q e o r t U k V)
    (last : ReportEdge Q e o t k k t V)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W) :
    ∃ z s, am_star Q e o z s ∧
      (∀ v, ExchangeFormSum Q e o r t k U a b c d I J N W v ↔ SameRow Q v z) ∧
      ∀ v, ExchangeFormSum Q e o r t k U I J N W a b c d v ↔ SameRow Q v s := by
  obtain ⟨_,_,_,_,_,left,_⟩ := first
  obtain ⟨_,_,_,_,_,middle,_⟩ := second
  obtain ⟨_,_,_,_,_,right,_⟩ := last
  obtain ⟨x,x',sx,fx,gx⟩ := left a b I J ra rb ri rj
  obtain ⟨y,y',sy,fy,gy⟩ := middle b c J N rb rc rj rn
  obtain ⟨v,v',sv,fv,gv⟩ := right c d N W rc rd rn rw
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,xy⟩ := add x y
  obtain ⟨q,xy'⟩ := add x' y'
  obtain ⟨z,pv⟩ := add p v
  obtain ⟨s,qv⟩ := add q v'
  exact ⟨z,s,ap_star_add w (ap_star_add w sx sy xy xy') sv pv qv,
    particle_form_sum_rows w fx fy fv xy pv,particle_form_sum_rows w gx gy gv xy' qv⟩

/-- The diagonal sum is nonnegative. It vanishes exactly when
    every adjacent pair agrees, so only constant profiles have zero energy. -/
theorem particle_energy_sum (w : rw_marked Q e o f M D₀ P)
    (first : ReportEdge Q e o e r U t U) (second : ReportEdge Q e o r t U k V)
    (last : ReportEdge Q e o t k k t V)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W) :
    ∃ z, ro_real_square Q e o z ∧
      (SameRow Q z o ↔ SameRow Q I J ∧ SameRow Q J N ∧ SameRow Q N W) ∧
      ∀ v, ExchangeFormSum Q e o r t k U I J N W I J N W v ↔ SameRow Q v z := by
  obtain ⟨_,_,_,_,_,_,left⟩ := first
  obtain ⟨_,_,_,_,_,_,middle⟩ := second
  obtain ⟨_,_,_,_,_,_,right⟩ := last
  obtain ⟨_,_,x,_,_,_,px,ij,fx⟩ := left I J ri rj
  obtain ⟨_,_,y,_,_,_,py,jn,fy⟩ := middle J N rj rn
  obtain ⟨_,_,v,_,_,_,pv,nw,fv⟩ := right N W rn rw
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,xy⟩ := add x y
  obtain ⟨z,sum⟩ := add p v
  have pp := ro_add w px py xy
  refine ⟨z,ro_add w pp pv sum,?_,particle_form_sum_rows w fx fy fv xy sum⟩
  constructor
  · intro zo
    obtain ⟨po,vo⟩ := ro_proper w pp pv ((ag_rows w am_refl am_refl zo).mp sum)
    obtain ⟨xo,yo⟩ := ro_proper w px py ((ag_rows w am_refl am_refl po).mp xy)
    exact ⟨ij.mp xo,jn.mp yo,nw.mp vo⟩
  rintro ⟨hij,hjn,hnw⟩
  have po := am_trans (am_rev ((rc_add_zero w (jn.mpr hjn)).mp xy)) (ij.mpr hij)
  exact am_trans (am_rev ((rc_add_zero w (nw.mpr hnw)).mp sum)) po

#print axioms ExchangeFormSum
#print axioms particle_form_sum_rows
#print axioms particle_form_sum
#print axioms particle_energy_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
