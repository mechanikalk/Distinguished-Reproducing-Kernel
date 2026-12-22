import ParticleCutoff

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

variable {F' G' H' I' J' : X → X → Prop}


/-- If two powers act alike on a coefficient at doubling, they
    act alike on it at every scalar. The blank case is essential. -/
theorem particle_transfer (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r)
    (rl : rpow_at Q e o r j l) (rm : rpow_at Q e o r k m)
    (sp : rpow_at Q e o s j p) (sq : rpow_at Q e o s k q)
    (eq : ∃ y, am_mul Q e o l x y ∧ am_mul Q e o m x y)
    (qx : am_mul Q e o q x z) :
    am_mul Q e o p x z := by
  rcases ro_cases w x with xo|nx
  · have zo := (am_zero w qx).mpr (.inr xo)
    exact am_move w (am_zero_right w (rpow_axis w sp)) am_refl (am_rev xo) (am_rev zo)
  obtain ⟨_,lx,mx⟩ := eq
  have jk := (rpow_faithful w two rl rm).mp (particle_action_cancel w nx lx mx)
  exact am_move w qx (rpow_congr w sq sp am_refl (am_rev jk)) am_refl am_refl

/-- Recover the response of this same section at every scalar
    from just the equation for doubling at every input. -/
theorem particle_gain_power (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (gain : SectionGain Q e o F' r l) (pow : rpow_at Q e o r j l) :
    SectionPower Q e o F' j := by
  intro s x y z sx fx
  have axis := an_sum_axis w am_unit am_unit two
  obtain ⟨u,rr,_⟩ := am_total w axis r
  obtain ⟨v,ru,_⟩ := am_total w axis u
  have rr' := rpow_succ (rpow_one w axis) two rr
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨a0,a1,a2,a3⟩ := particle_gain_terms w kc two three sec gain fx law rr ru
  have rs := ad_axis w sx
  obtain ⟨h,ss,_⟩ := am_total w rs s
  obtain ⟨k,sh,_⟩ := am_total w rs h
  have ss' := rpow_succ (rpow_one w rs) two ss
  obtain ⟨p,rp,sp,_⟩ := rpow_total w rs (rpow_count pow)
  obtain ⟨_,sb,_⟩ := am_total w rs b
  obtain ⟨_,hc,_⟩ := am_total w (rpow_axis w ss') c
  obtain ⟨_,kd,_⟩ := am_total w (rpow_axis w (rpow_succ ss' three sh)) d
  have pa := particle_transfer w two pow (rpow_zero axis) sp (rpow_zero rs)
    ⟨a,a0,am_one_left⟩ am_one_left
  have pb := particle_transfer w two pow (rpow_one w axis) sp (rpow_one w rs) a1 sb
  have pc := particle_transfer w two pow rr' sp ss' a2 hc
  have pd := particle_transfer w two pow (rpow_succ rr' three ru) sp (rpow_succ ss' three sh) a3 kd
  obtain ⟨_,pz,_⟩ := am_total w rp z
  have output := particle_ray_scale w (law e x z am_one_left fx) pa pb pc pd pz
  obtain ⟨w',fy⟩ := (particle_span w kc two three sec y).1
  have input := particle_dilate_law w law sx ss sh sb hc kd e y w' am_one_left fy
  exact ⟨p,w',sp,am_move w pz am_refl am_refl (particle_ray_same w output input),fy⟩

/-- No power law, value of the gain, or count of possible
    gains is assumed in the forward test. -/
theorem particle_gain_iff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    SectionGain Q e o F' r l ↔
      ∃ j, rpow_at Q e o r j l ∧ SectionPower Q e o F' j ∧
        ∀ k, SectionPower Q e o F' k → SameRow Q k j := by
  constructor
  · intro gain
    obtain ⟨x,z,fx,nz⟩ := live
    have axis := an_sum_axis w am_unit am_unit two
    obtain ⟨u,rr,_⟩ := am_total w axis r
    obtain ⟨v,ru,_⟩ := am_total w axis u
    have one := rpow_one w axis
    have square := rpow_succ one two rr
    obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
    obtain ⟨a0,⟨_,lb,rb⟩,⟨_,lc,uc⟩,⟨_,ld,vd⟩⟩ :=
      particle_gain_terms w kc two three sec gain fx law rr ru
    have existsPower : ∃ j, rpow_at Q e o r j l := by
      rcases particle_ray_live w nz (law e x z am_one_left fx) with na|nb|nc|nd
      · exact ⟨o,rpow_move w (rpow_zero axis) am_refl am_refl (particle_action_cancel w na am_one_left a0)⟩
      · exact ⟨e,rpow_move w one am_refl am_refl (particle_action_cancel w nb rb lb)⟩
      · exact ⟨r,rpow_move w square am_refl am_refl (particle_action_cancel w nc uc lc)⟩
      exact ⟨t,rpow_move w (rpow_succ square three ru) am_refl am_refl (particle_action_cancel w nd vd ld)⟩
    obtain ⟨j,pow⟩ := existsPower
    refine ⟨j,pow,particle_gain_power w kc two three sec gain pow,?_⟩
    intro k other
    obtain ⟨y,rx,_⟩ := am_total w axis x
    obtain ⟨_,_,kp,mz,fy⟩ := other r x y z rx fx
    obtain ⟨_,lz,fy'⟩ := gain x y z rx fx
    have same := particle_section_single w kc two three sec fy fy'
    exact (rpow_faithful w two kp pow).mp
      (particle_action_cancel w nz (am_move w mz am_refl am_refl same) lz)
  rintro ⟨_,pow,power,_⟩
  exact particle_power_gain w power pow

#print axioms particle_transfer
#print axioms particle_gain_power
#print axioms particle_gain_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
