import ThermalMultiplier

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The constant and mixed terms are fixed by the two original
    readings. In row notation, 1+N = E+6Z. -/
theorem thermal_product_identity (w : rw_marked Q e o f M D P)
    (ex : IntrinsicSum Q e p x) (ew : IntrinsicSum Q e q W)
    (xw : IntrinsicSum Q x W E) (prod : am_mul Q e o x W N)
    (sy : am_mul Q e o s Y p) (rb : am_mul Q e o r B q) (yb : am_mul Q e o Y B Z) :
    ∃ g h, am_mul Q e o s r g ∧ am_mul Q e o g Z h ∧
      ∃ t, IntrinsicSum Q e N t ∧ IntrinsicSum Q E h t := by
  obtain ⟨g,sr,_⟩ := am_total w (ad_axis w sy) r
  obtain ⟨h,gz,_⟩ := am_total w (am_closed w sr (ad_axis w rb)) Z
  have pq := aq_quad w sr yb sy rb gz
  obtain ⟨v,xq,_⟩ := am_total w (ad_axis w prod) q
  have qh := ad_right w (an_group w) ex am_one_left pq xq
  have xv := ag_distrib w ew (am_one_right w (ad_axis w prod)) xq prod
  obtain ⟨t,en⟩ := (an_group w).reversible.toProbeSum.total e N
  obtain ⟨u,wh⟩ := (an_group w).reversible.toProbeSum.total W h
  have ev := az_rotate w ew qh wh
  have xu := az_rotate w xv (an_swap w ev) (an_swap w en)
  exact ⟨g,h,sr,gz,t,en,thermal_regroup w xw wh xu⟩

/-- Read the two positive channel multipliers, their sum and their
    product. Both use the same counts and the same normalized unit. -/
theorem thermal_channels_energy (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pt : ro_positive Q e o T) (atb : am_mul Q e o a T b)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (sn : am_mul Q e o s n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n) (yb : am_mul Q e o Y B Z) :
    ∃ x W p q u v A C E N U, ro_positive Q e o x ∧ ro_positive Q e o W ∧
      am_mul Q e o k x i ∧ am_mul Q e o l W i ∧
      am_mul Q e o s Y p ∧ IntrinsicSum Q e p x ∧ am_mul Q e o r B q ∧ IntrinsicSum Q e q W ∧
      am_mul Q e o T x u ∧ am_mul Q e o T W v ∧ am_mul Q e o r u A ∧ am_mul Q e o s Y A ∧
      am_mul Q e o r v C ∧ am_mul Q e o s B C ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ IntrinsicSum Q u v U ∧ am_mul Q e o T E U ∧
      ro_positive Q e o E ∧ ro_positive Q e o N ∧ ro_positive Q e o U ∧
      (∃ t z, IntrinsicSum Q Y B t ∧ am_mul Q e o r U z ∧ am_mul Q e o s t z) ∧
      ∃ g h t, am_mul Q e o s r g ∧ am_mul Q e o g Z h ∧
        IntrinsicSum Q e N t ∧ IntrinsicSum Q E h t := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have rr := am_star_axis w (ro_self w pr.1)
  have double : ∀ {a b}, IntrinsicSum Q a a b → am_mul Q e o r a b := by
    intro c d cd
    obtain ⟨z,rc,_⟩ := am_total w rr c
    exact am_move w rc am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) two am_one_left am_one_left rc) cd)
  obtain ⟨p,x,sy,ex,px,kx⟩ := thermal_multiplier w ps py sn mk ky
  obtain ⟨q,W,rb,ew,pw,lw⟩ := thermal_multiplier w pr pb (double nn) jl lb
  obtain ⟨u,A,tx,pu,ru,sy'⟩ := thermal_mode_energy w pa pt py px atb sa (double bb) ky kx
  obtain ⟨v,C,tw,pv,rv,sb⟩ := thermal_mode_energy w pa pt pb pw atb sa (double bb) lb lw
  obtain ⟨E,xw⟩ := (an_group w).reversible.toProbeSum.total x W
  obtain ⟨N,prod,_⟩ := am_total w (am_star_axis w (ro_self w px.1)) W
  obtain ⟨U,te,_⟩ := am_total w (ad_axis w tx) E
  have uv := ag_distrib w xw tx tw te
  obtain ⟨t,yt⟩ := (an_group w).reversible.toProbeSum.total Y B
  obtain ⟨z,rz,_⟩ := am_total w rr U
  obtain ⟨d,st,_⟩ := am_total w (ad_axis w sa) t
  have dz := (an_group w).single (ag_distrib w yt sy' sb st) (ag_distrib w uv ru rv rz)
  obtain ⟨g,h,sr,gz,l',en,eh⟩ := thermal_product_identity w ex ew xw prod sy rb yb
  exact ⟨x,W,p,q,u,v,A,C,E,N,U,px,pw,kx,lw,sy,ex,rb,ew,tx,tw,ru,sy',rv,sb,xw,prod,uv,te,
    ro_rise w px.1 pw xw,ro_times w px pw prod,ro_rise w pu.1 pv uv,
    ⟨t,z,yt,rz,am_move w st am_refl am_refl dz⟩,g,h,l',sr,gz,en,eh⟩

#print axioms thermal_product_identity
#print axioms thermal_channels_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
