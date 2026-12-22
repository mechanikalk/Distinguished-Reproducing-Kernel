import ParticleProbe
import ParticleOrigin
import ParticleLabels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A measured common response scales the whole cubic, including
    observations outside the order shells used to test it. -/
theorem particle_mode_chain (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (unit : SameRow Q U e) (inv : IntrinsicSum Q e V o)
    (mode : RadialMode Q e o K U V r t k l a b c d) :
    (ZFlux Q e o l o e a b ∧ ZFlux Q e o l e r b c ∧
    ZFlux Q e o l r t c d ∧ ZFlux Q e o l t k d o) ∧
    ∀ A E F G, FluxAction Q e o U V r t k a b c d A E F G →
      ∀ q y z, RayValue Q e o q a b c d y → RayValue Q e o q A E F G z → am_mul Q e o l y z := by
  obtain ⟨ra,rb,rc,rd,_,A,E,F,G,rA,rE,rF,rG,⟨a0,a1,a2,a3⟩,gain⟩ := mode
  obtain ⟨la,lb,lc,ld⟩ := (particle_gain_readings w kc lp two three third twice
    ra rb rc rd rA rE rF rG).mp gain
  refine ⟨⟨(particle_entry_flux w unit inv).mp ⟨A,a0,la⟩,
    (particle_entry_flux w unit inv).mp ⟨E,a1,lb⟩,
    (particle_entry_flux w unit inv).mp ⟨F,a2,lc⟩,
    (particle_entry_flux w unit inv).mp ⟨G,a3,ld⟩⟩,?_⟩
  intro i j n v output q y z read test
  have ru : Aligned Q e U := ad_axis w (am_move w (am_one_left (o:=o) (x:=e)) (am_rev unit) am_refl am_refl)
  have rv := az_diff_axis w am_unit (am_null w) inv
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := particle_action w two three four ru rv ra rb rc rd
  obtain ⟨ax,ey,fz,gw⟩ := unique A E F G ⟨a0,a1,a2,a3⟩
  obtain ⟨ix,jy,nz,vw⟩ := unique i j n v output
  have ai := am_move w la am_refl am_refl (am_trans ax (am_rev ix))
  have bj := am_move w lb am_refl am_refl (am_trans ey (am_rev jy))
  have cn := am_move w lc am_refl am_refl (am_trans fz (am_rev nz))
  have dl := am_move w ld am_refl am_refl (am_trans gw (am_rev vw))
  obtain ⟨_,ly,_⟩ := am_total w (ad_axis w la) y
  exact am_move w ly am_refl am_refl
    (particle_ray_same w (particle_ray_scale w read ai bj cn dl ly) test)

/-- Recover every normalized radial flux path as a measured
    response, including the label at the blank row. -/
theorem particle_mode_unit (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (unit : SameRow Q U e) (inv : IntrinsicSum Q e V o) :
    RadialMode Q e o K U V r t k l e b c d ↔ RadialFlux Q e o r t k l b c d := by
  refine ⟨fun mode => (particle_mode_chain w kc lp two three four third twice unit inv mode).1,?_⟩
  intro flux
  obtain ⟨pb,pc,pd,_⟩ := (particle_flux_chain w two three four).mp flux
  have rb := zcoeff_axis pb
  have rc := zcoeff_axis pc
  have rd := zcoeff_axis pd
  obtain ⟨A,a0,la⟩ := (particle_entry_flux w unit inv).mpr flux.1
  obtain ⟨E,a1,lb⟩ := (particle_entry_flux w unit inv).mpr flux.2.1
  obtain ⟨F,a2,lc⟩ := (particle_entry_flux w unit inv).mpr flux.2.2.1
  obtain ⟨G,a3,ld⟩ := (particle_entry_flux w unit inv).mpr flux.2.2.2
  have rA := am_closed w la am_unit
  have rE := am_closed w lb rb
  have rF := am_closed w lc rc
  have rG := am_closed w ld rd
  exact ⟨am_unit,rb,rc,rd,particle_live_origin w kc lp two three b c d,
    A,E,F,G,rA,rE,rF,rG,⟨a0,a1,a2,a3⟩,
    (particle_gain_readings w kc lp two three third twice am_unit rb rc rd rA rE rF rG).mpr
      ⟨la,lb,lc,ld⟩⟩

/-- Every live profile in this comparison has a live value at
    the origin and normalizes to the unit using its own scale. -/
theorem particle_mode_normal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (unit : SameRow Q U e) (inv : IntrinsicSum Q e V o)
    (mode : RadialMode Q e o K U V r t k l a b c d) :
    (¬ SameRow Q a o) ∧ ∃ B C D, RadialMode Q e o K U V r t k l e B C D ∧
      am_mul Q e o a B b ∧ am_mul Q e o a C c ∧ am_mul Q e o a D d := by
  have flux := (particle_mode_chain w kc lp two three four third twice unit inv mode).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,ny⟩ := mode.2.2.2.2.1
  have live := particle_ray_live w ny read
  obtain ⟨B,C,D,first,ab,ac,ad⟩ := particle_origin_scale w two three four mode.1 live flux
  exact ⟨particle_origin_live w two three four live flux,B,C,D,
    (particle_mode_unit w kc lp two three four third twice unit inv).mpr first,ab,ac,ad⟩

#print axioms particle_mode_chain
#print axioms particle_mode_unit
#print axioms particle_mode_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
