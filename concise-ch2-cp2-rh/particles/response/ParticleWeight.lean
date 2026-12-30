import ParticleIdentify

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d g h p r t : X}

/-- Test a single set of coefficients against the density-weighted
    contraction at every measured point. -/
def ContractionLaw (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (a b c d : X) : Prop :=
  ∀ x u q s m B C D, DegreeRow Q e o K x u q s m B C D →
    ∃ S j, am_mul Q e o q s S ∧ am_mul Q e o q S j ∧ RayValue Q e o q a b c d j

/-- The quadrance and spread sum to one, so the measured contraction
    satisfies q²s + q³ = q². No division by the quadrance is used. -/
theorem particle_weight (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) : ContractionLaw Q e o K o o e g := by
  intro x u q s m B C D row
  obtain ⟨_,v,_,j,qs,_,qq,_,sv,_,_,qd,_⟩ := particle_row_normal w kc lp two three row
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rq := ad_axis w qq
  have rv := am_closed w qq rq
  obtain ⟨S,qs',_⟩ := am_total w rq s
  have qj := particle_reassociate w qq qs' (aq_comm w sv rv)
  have jd := ad_right w (an_group w) (an_swap w qs) sv qd am_one_left
  obtain ⟨n,vg,_⟩ := am_total w rv g
  obtain ⟨p,qn,_⟩ := am_total w rq n
  have dg := am_compose w qd vg qn
  have dp := ag_distrib w neg (am_one_right w (ad_axis w dg)) dg (am_zero_right w (ad_axis w dg))
  have vp := an_swap w (az_rotate w (an_swap w dp) (an_swap w jd) (zero j).1)
  exact ⟨S,j,qs',qj,v,v,n,v,n,p,qq,am_one_right w rv,vg,(zero v).1,(zero n).1,qn,vp⟩

/-- The attained section orders already distinguish this calculation
    from every other cubic on the quadrance. -/
theorem particle_weight_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (neg : IntrinsicSum Q e g o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (law : ContractionLaw Q e o K a b c d) :
    SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c e ∧ SameRow Q d g := by
  have rg := az_diff_axis w am_unit (am_null w) neg
  refine particle_identify w kc lp two three third twice ra rb rc rd
    (am_null w) (am_null w) am_unit rg ?_
  intro u order
  obtain ⟨_,_,⟨y,z,fy,_⟩,power⟩ := order
  obtain ⟨_,_,pow,_⟩ := power e y y z am_one_left fy
  obtain ⟨x,q,s,m,B,C,D,row⟩ := particle_row_count w kc lp two three (rpow_count pow)
  obtain ⟨S,j,qs,qj,ray⟩ := law x u q s m B C D row
  obtain ⟨T,k,qt,qk,v,i,n,l,r',p',qq,vi,vn,oi,on',qr,lp'⟩ :=
    particle_weight w kc lp two three neg x u q s m B C D row
  have kj := am_congr w qk qj am_refl (am_congr w qt qs am_refl am_refl)
  exact ⟨x,q,s,m,B,C,D,j,row,ray,v,i,n,l,r',p',qq,vi,vn,oi,on',qr,
    (ag_rows w am_refl am_refl kj).mp lp'⟩

#print axioms ContractionLaw
#print axioms particle_weight
#print axioms particle_weight_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
