import ThermalMassScale
import ThermalMassRadii
import ThermalCoupledUnique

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

/-- Read both totals at the same denominator. Their product Z
    satisfies G+108Z=3, (3F+4)(9Z)=1 and N=(9F)^2 Z.
    These equations hold for any two covering mode readings. -/
theorem thermal_mass_identity (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r g)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (gg : am_mul Q e o g g H)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h n)
    (atm : am_mul Q e o n T m) (ase : am_mul Q e o n S e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (first : ModeReading Q e o K L n m X₁ B₁ Z₁)
    (last : ModeReading Q e o K L n e X₂ B₂ Z₂)
    (prod : am_mul Q e o Z₁ Z₂ Z) :
    (∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s) ∧
    ∃ z l i y j, am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
      am_mul Q e o d Z i ∧ am_mul Q e o l i e ∧ am_mul Q e o d F y ∧
      am_mul Q e o y y j ∧ am_mul Q e o j Z N := by
  obtain ⟨⟨_,_,tt,ss,tu⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,fg,pf,pg,_,_,_,⟨_,_,rb,si,cg⟩,⟨z,l,y,sf,zc,hg,df⟩,_⟩ :=
    thermal_coupled_products w two three four nine mp tt ss tu pair
  obtain ⟨x,W,i,q,_,_,_,_,_,j,t,_,_,_,_,_,_,_,_,_,outer,im,inner,jp,_,xy,_,qt,_⟩ := pair
  have ch := rc_succ cm mh
  have cn := count_add w ch ch hh
  obtain ⟨u,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have mn := thermal_add_lt w (roc_next w mh) (roc_next w mh) mm hh
  have eh : ro_less Q e o e h := ⟨m,⟨roc_nonnegative w cm,nm⟩,an_swap w mh⟩
  have en := thermal_add_lt w eh eh two hh
  obtain ⟨_,_,gu⟩ := thermal_mass_radii w k' l' two three five six cn cm nm mm mn atm outer first
  obtain ⟨_,_,gv⟩ := thermal_mass_radii w k' l' two three five six cn (count_one w)
    (am_one_live w) two en ase inner last
  obtain ⟨_,eq,_,iq,_⟩ := thermal_geometry_read w outer
  obtain ⟨_,et,_,jt,_⟩ := thermal_geometry_read w inner
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) mh
  have pn := ro_rise w ph.1 ph hh
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have pt := (ro_pos_iff w).mpr ((ro_dilate w pn (am_zero_right w (ad_axis w atm)) atm).mpr
    ((ro_pos_iff w).mp pm))
  have pq := (thermal_outer_mode w two three outer pt).1
  obtain ⟨v,qv,_⟩ := am_total w (am_star_axis w (ro_self w pq.1)) t
  have hz := thermal_mass_product w (am_move w mp (am_rev im) (am_rev jp) am_refl)
    iq jt qv gu gv prod gg
  obtain ⟨u',sv,_⟩ := am_total w (ad_axis w sf) v
  have ge := thermal_second_exchange w two three four eq et xy qt qv rb si cg sv
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have lv := thermal_exchange_scale w ps nine sf zc hg df sv ge
  obtain ⟨i',j',dz,li,jj,jn⟩ := thermal_mass_scale w (ro_times w pr pr four)
    pf pg four nine six gg hg df lv hz fg
  exact ⟨⟨v,u',hz,sv,ge⟩,z,l,i',y,j',sf,zc,dz,li,df,jj,jn⟩

#print axioms thermal_mass_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
