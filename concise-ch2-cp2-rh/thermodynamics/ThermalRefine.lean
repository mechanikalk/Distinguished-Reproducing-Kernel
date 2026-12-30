import ThermalGapDouble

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

/-- On the count axis, repeated equal splits control the gap
    without any assumption about the size of the diagonal. -/
theorem thermal_refine (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cm : rc_count Q e o m) (cell : RadialCell Q e o H A B) (ag : IntrinsicSum Q A G B) :
    ∃ l u d p, RadialBand Q e o H l u ∧ IntrinsicSum Q l d u ∧
      am_mul Q e o m d p ∧ RadialLe Q e o p G ∧ RadialLe Q e o d G := by
  refine rc_induct cm (fun i => ∀ h a b g, RadialCell Q e o h a b → IntrinsicSum Q a g b →
    ∃ l u d p, RadialBand Q e o h l u ∧ IntrinsicSum Q l d u ∧
      am_mul Q e o i d p ∧ RadialLe Q e o p g ∧ RadialLe Q e o d g) ?_ ?_ H A B G cell ag
  · intro i io h a b g base gap
    obtain ⟨_,_,_,_,_,v,_,av,nv⟩ := thermal_cell_read w base
    have ng := ro_transport w nv ((an_group w).cancel av gap am_refl)
    exact ⟨a,b,g,o,thermal_band_point w base,gap,
      am_move w am_zero_left (am_rev io) am_refl am_refl,
      ⟨g,ng,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,thermal_le_same w am_refl⟩
  intro i j ci ih succ h a b g base gap
  obtain ⟨x,q,r,half,xx,_⟩ := thermal_bisect_shell w k' l' base
  obtain ⟨_,_,_,_,_,v,_,qv,nv⟩ := thermal_cell_read w half
  obtain ⟨t,u,y,vt,tu,_,uy,ny⟩ := thermal_radial_gap_double w base half xx qv gap
  obtain ⟨l,z,d,p,band,ld,idp,pv,dv⟩ := ih x q r v half qv
  obtain ⟨L,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨U,zz⟩ := (an_group w).reversible.toProbeSum.total z z
  obtain ⟨D',dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨k,jd,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ ci succ))) d
  obtain ⟨s,js,_⟩ := am_total w (ad_axis w jd) D'
  have pd := ad_right w (an_group w) succ idp am_one_left jd
  have kt := thermal_le_add w pv dv pd vt
  have ug : RadialLe Q e o u g := ⟨y,ny,uy⟩
  have tg := thermal_le_trans w ⟨t,ro_add w nv nv vt,tu⟩ ug
  exact ⟨L,U,D',s,thermal_band_join band band xx ll zz,raq_medial w ld ld ll dd zz,js,
    thermal_le_trans w (thermal_le_add w kt kt (ag_distrib w dd jd jd js) tu) ug,
    thermal_le_trans w (thermal_le_add w dv dv dd vt) tg⟩

#print axioms thermal_refine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
