import RHFirst

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}

/-- Complementary parameters share a Casimir, before any reality test. -/
theorem casimir_swap (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (cs : Casimir Q e o s c) : Casimir Q e o t c := by
  obtain ⟨b,q,u,v,sb,prod,neg,two,four⟩ := cs
  have rt := az_diff_axis w (ad_axis w prod) am_unit st
  have bt := (an_group w).cancel sb st am_refl
  exact ⟨s,q,u,v,an_swap w st,ah_reverse w rt (am_move w prod am_refl bt am_refl),neg,two,four⟩

/-- The Weyl pair exhausts the entire fibre, including the double point. -/
theorem casimir_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (st : IntrinsicSum Q s t e) (cs : Casimir Q e o s c) (a : X) :
    Casimir Q e o a c ↔ a = s ∨ a = t := by
  refine ⟨?_,?_⟩
  · rintro ⟨b,p,r,h,ab,ap,pr,rr,hh⟩
    obtain ⟨j,q,u,v,sj,sq,qu,uu,vv⟩ := cs
    have g := an_group w
    have jt := g.cancel sj st am_refl
    have ru := ri_half_unique w rr uu (ri_half_unique w hh vv am_refl)
    have pq := an_unique w (an_swap w pr) (an_swap w ((ag_rows w am_refl (am_rev ru) am_refl).mp qu))
    have rt := az_diff_axis w (ad_axis w sq) am_unit st
    exact split_fibre w pin ab st ap
      (ah_reverse w rt (am_move w sq am_refl jt (am_rev pq)))
  rintro (rfl|rfl)
  · exact cs
  exact casimir_swap w st cs

/-- At the scale δ⁻² the Mellin exponents a=s−1 and b=−s
    correspond to boundary exponents x=−2a and y=−2b.
    This states the coefficient calculation, with no analytic powers. -/
def Exponents (Q : X → X → Prop) (o s t a b x y : X) : Prop :=
  IntrinsicSum Q t a o ∧ IntrinsicSum Q s b o ∧
  IntrinsicSum Q t t x ∧ IntrinsicSum Q s s y ∧
  (∃ u, IntrinsicSum Q a a u ∧ IntrinsicSum Q u x o) ∧
  (∃ v, IntrinsicSum Q b b v ∧ IntrinsicSum Q v y o)

theorem exponent_star (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (nr : IntrinsicSum Q t a o) (ns : IntrinsicSum Q s b o)
    (rs : Aligned Q e s) : am_star Q e o a b ↔ Critical Q e o s := by
  have g := an_group w
  have rt := az_diff_axis w rs am_unit st
  constructor
  · intro ab
    obtain ⟨u,_,tu,_,_⟩ := am_star_total w rt
    obtain ⟨j,ub⟩ := g.reversible.toProbeSum.total u b
    have jo := am_star_congr w (ap_star_add w tu ab nr ub) am_star_zero am_refl
    have us := g.cancel (an_swap w ub) (an_swap w ns) jo
    exact ⟨t,am_star_rev w (am_star_move w tu am_refl us),st⟩
  rintro ⟨j,sj,sum⟩
  have ts := am_star_rev w (am_star_move w sj am_refl (g.cancel sum st am_refl))
  obtain ⟨u,_,au,_,_⟩ := am_star_total w (az_diff_axis w rt (am_null w) nr)
  obtain ⟨v,su⟩ := g.reversible.toProbeSum.total s u
  have vo := am_star_congr w (ap_star_add w ts au nr su) am_star_zero am_refl
  exact am_star_move w au am_refl (g.cancel su ns vo)

/-- The two exponent labels add to two and multiply to minus the
    actual Casimir. Reflection exchanges both ordered pairs. -/
theorem exponent_pair (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (cs : Casimir Q e o s c) :
    ∃ a b x y, Exponents Q o s t a b x y ∧ Exponents Q o t s b a y x ∧
      (∃ j, IntrinsicSum Q e e j ∧ IntrinsicSum Q x y j) ∧
      (∃ k, am_mul Q e o x y k ∧ IntrinsicSum Q k c o) ∧
      (am_star Q e o a b ↔ Critical Q e o s) := by
  obtain ⟨i,q,u,v,si,prod,neg,two,four⟩ := cs
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have plus := g.reversible.toProbeSum.total
  have rs := ad_axis w prod
  obtain ⟨a,ta,_⟩ := g.inverse t
  obtain ⟨b,sb,_⟩ := g.inverse s
  obtain ⟨x,tt⟩ := plus t t
  obtain ⟨y,ss⟩ := plus s s
  obtain ⟨m,aa⟩ := plus a a
  obtain ⟨n,bb⟩ := plus b b
  obtain ⟨j,ee⟩ := plus e e
  have ax := raq_medial w (an_swap w ta) (an_swap w ta) aa tt (zero o).1
  have by' := raq_medial w (an_swap w sb) (an_swap w sb) bb ss (zero o).1
  have split := an_swap w st
  have xy := raq_medial w split split tt ss ee
  have rt := az_diff_axis w rs am_unit st
  have ts := ah_reverse w rt (am_move w prod am_refl (g.cancel si st am_refl) am_refl)
  obtain ⟨p,tp,_⟩ := am_total w rt y
  obtain ⟨k,xk,_⟩ := am_total w (an_sum_axis w rt rt tt) y
  have qq := ag_distrib w ss ts ts tp
  have pp := ad_right w g tt tp tp xk
  have pv := raq_medial w neg neg qq two (zero o).1
  have kc := raq_medial w pv pv pp four (zero o).1
  exact ⟨a,b,x,y,⟨ta,sb,tt,ss,⟨m,aa,ax⟩,⟨n,bb,by'⟩⟩,
    ⟨sb,ta,ss,tt,⟨n,bb,by'⟩,⟨m,aa,ax⟩⟩,⟨j,ee,xy⟩,⟨k,xk,kc⟩,exponent_star w st ta sb rs⟩

/-- The same state witnesses both finite boundary conditions. -/
theorem boundary_swap (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (n : X) : Boundary Q e o n s ↔ Boundary Q e o n t := by
  constructor
  · rintro ⟨c,z,r,h,cs,shift,path,closed⟩
    exact ⟨c,z,r,h,casimir_swap w st cs,shift,path,closed⟩
  rintro ⟨c,z,r,h,ct,shift,path,closed⟩
  exact ⟨c,z,r,h,casimir_swap w (an_swap w st) ct,shift,path,closed⟩

#print axioms casimir_swap
#print axioms casimir_fibre
#print axioms exponent_star
#print axioms exponent_pair
#print axioms boundary_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
