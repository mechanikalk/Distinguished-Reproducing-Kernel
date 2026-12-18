import RHEnergy
import RHShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f b z : X}

/-- Rotate a real square root of b by a quarter turn. Its square is
    the negative z. Halving one plus this rotated root gives a scalar s
    whose difference from its complement squares to z. -/
theorem first_square (w : rw_marked Q e o f M D P)
    (rsq : ro_real_square Q e o b) (neg : IntrinsicSum Q b z o) :
    ∃ s t d, Aligned Q e s ∧ IntrinsicSum Q s t e ∧
      IntrinsicSum Q t d s ∧ am_mul Q e o d d z := by
  obtain ⟨a,_,aa⟩ := rsq
  have ra := ad_axis w aa
  have group := an_group w
  obtain ⟨n,en,_⟩ := group.inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  have ri := ad_axis w ii
  obtain ⟨d,ia,_⟩ := am_total w ri a
  obtain ⟨y,ib,_⟩ := am_total w ri b
  obtain ⟨p,iy,_⟩ := am_total w ri y
  have pz := am_congr w (am_compose w ii ib iy) ((an_left w en).mpr neg) am_refl am_refl
  have da := am_compose w ia aa ib
  have dd := am_compose w ia (aq_comm w da ra) (am_move w iy am_refl am_refl pz)
  obtain ⟨u,ru,ed,_⟩ := ah_sum w am_unit (am_closed w ia ra)
  obtain ⟨two,r2,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨h,rh,_,_,half,_,_,_⟩ := am_inverse w r2 (ri_two_live w ee)
  obtain ⟨s,hu,_⟩ := am_total w rh u
  obtain ⟨v,ts,_⟩ := am_total w r2 s
  have vu := am_congr w (am_compose w half hu ts) am_one_left am_refl am_refl
  have ss := (ri_double w ee).mp (am_move w ts am_refl am_refl vu)
  obtain ⟨t,st⟩ := group.reversible.onto s e
  exact ⟨s,t,d,am_closed w hu ru,st,an_swap w (az_difference w ed ss st),dd⟩

variable {n r s t c : X}

/-- A zero in the normalized radial coordinate at rank n. The shift is
    part of the recurrence. Its reality is deliberately absent here. -/
def Boundary (Q : X → X → Prop) (e o n s : X) : Prop :=
  ∃ c z r h, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
    Prefix Q e o z n r h ∧ SameRow Q r o

theorem boundary_line (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (root : Boundary Q e o n s) :
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨c,z,r,h,hc,shift,path,closed⟩ := root
  obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := hc
  obtain ⟨d,diff⟩ := (an_group w).reversible.onto t s
  have dd := shift_square w st prod neg twice four shift diff
  have rz := am_closed w dd (ad_axis w dd)
  exact ⟨ad_axis w prod,(shift_iff w pin
    ⟨t,q,u,v,st,prod,neg,twice,four⟩ shift).mp (boundary_energy w rz path closed)⟩

/-- At the first exterior rank, pick z=−5 by forming five from the
    recovered unit. Start with flux two. The new flux is −3, so the
    new radial value vanishes while the flux remains nonzero. -/
theorem first_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) :
    ∃ a l z k, IntrinsicSum Q b e a ∧ IntrinsicSum Q a b l ∧ IntrinsicSum Q l z o ∧
      ro_real_square Q e o l ∧ Prefix Q e o z b o k ∧ ¬ SameRow Q k o := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,three⟩ := group.reversible.toProbeSum.total b e
  obtain ⟨l,five⟩ := group.reversible.toProbeSum.total a b
  obtain ⟨z,lz,_⟩ := group.inverse l
  obtain ⟨g,eg,_⟩ := group.inverse e
  obtain ⟨k,bz⟩ := group.reversible.toProbeSum.total b z
  have ak := raq_medial w five (zero z).1 (zero a).2 bz lz
  have pb := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pa := ro_rise w pb.1 (ro_unit w) three
  have pl := ro_add w pa.1 pb.1 five
  have ag := ah_reverse w (am_star_axis w (ro_self w pa.1)) ((an_left w eg).mpr ak)
  have rz := az_diff_axis w (am_star_axis w (ro_self w pl)) (am_null w) lz
  have edge : Edge Q e o z e e b b o k :=
    ⟨two,a,e,z,g,three,am_one_left,am_one_right w rz,bz,ag,eg⟩
  refine ⟨a,l,z,k,three,five,lz,pl,advance (initial two) edge,?_⟩
  intro ko
  exact pa.2 (group.cancel (an_swap w ((ag_rows w am_refl ko am_refl).mp ak)) (zero o).1 am_refl)

/-- A root at the first exterior rank, with Casimir −6. No root,
    square root, field, or positivity premise is supplied. -/
theorem first_boundary (w : rw_marked Q e o f M D P) :
    ∃ b a j s c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e a ∧
      IntrinsicSum Q a a j ∧ IntrinsicSum Q j c o ∧ Casimir Q e o s c ∧ Boundary Q e o b s := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,two⟩ := plus e e
  obtain ⟨a,l,z,k,three,five,lz,sq,path,_⟩ := first_step w two
  obtain ⟨s,t,d,rs,st,diff,dd⟩ := first_square w sq lz
  obtain ⟨q,prod,_⟩ := am_total w rs t
  obtain ⟨u,neg,_⟩ := group.inverse q
  obtain ⟨v,twice⟩ := plus u u
  obtain ⟨c,four⟩ := plus v v
  obtain ⟨p,shift⟩ := plus c e
  have same := am_congr w (shift_square w st prod neg twice four shift diff) dd am_refl am_refl
  have cz := (ag_rows w am_refl am_refl same).mp shift
  obtain ⟨j,lj⟩ := plus l e
  have six := raq_medial w five (zero e).1 (zero a).2 three lj
  have jc := raq_medial w (zero l).2 (an_swap w cz) lj (zero c).1 lz
  have hc : Casimir Q e o s c := ⟨t,q,u,v,st,prod,neg,twice,four⟩
  exact ⟨b,a,j,s,c,two,three,six,jc,hc,c,z,o,k,hc,cz,path,am_refl⟩

#print axioms first_square
#print axioms boundary_line
#print axioms first_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
