import ParticleDilation
import ParticleSample
import ParticleOrders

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

/-- A single count describes the response of the section to
    every scalar displacement. No candidate orders occur here. -/
def SectionPower (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (j : X) : Prop :=
  ∀ s x y z, am_mul Q e o s x y → F' x z →
    ∃ u v, rpow_at Q e o s j u ∧ am_mul Q e o u z v ∧ F' y v

/-- Test whether that response can be observed at a nonblank
    value in the span of the actual compact columns. -/
def SectionOrder (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (j : X) : Prop :=
  ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ SectionPower Q e o F' j

/-- A common response at one displacement only. No count,
    scaling exponent or iteration is part of this test. -/
def SectionGain (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) (r l : X) : Prop :=
  ∀ x y z, am_mul Q e o r x y → F' x z → ∃ v, am_mul Q e o l z v ∧ F' y v

theorem particle_power_gain (w : rw_marked Q e o f M D₀ P)
    (power : SectionPower Q e o F' j) (pow : rpow_at Q e o r j l) :
    SectionGain Q e o F' r l := by
  intro x y z rx fx
  obtain ⟨_,v,other,mul,fy⟩ := power _ _ _ _ rx fx
  exact ⟨v,am_move w mul (rpow_congr w other pow am_refl am_refl) am_refl am_refl,fy⟩

/-- Transport the whole ray using the common power on its outputs. -/
theorem particle_output_law (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (law : RayLaw Q e o F' x a b c d) (gain : SectionGain Q e o F' r l)
    (rx : am_mul Q e o r x y)
    (la : am_mul Q e o l a A) (lb : am_mul Q e o l b B)
    (lc : am_mul Q e o l c C) (ld : am_mul Q e o l d D) :
    RayLaw Q e o F' y A B C D := by
  intro s u z sy fz
  obtain ⟨v,sx,_⟩ := am_total w (ad_axis w sy) x
  obtain ⟨p,fp⟩ := (particle_span w kc two three sec v).1
  obtain ⟨_,mul,hit⟩ := gain v u p (raq_cross w sx rx sy) fp
  have eq := particle_section_single w kc two three sec hit fz
  have lp := am_move w mul am_refl am_refl eq
  exact particle_ray_scale w (law s v p sx fp) la lb lc ld lp

/-- Compare the same response by acting on the input and the
    output. The four coefficient comparisons hold even at zero. -/
theorem particle_gain_terms (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (gain : SectionGain Q e o F' r l) (fx : F' x z) (law : RayLaw Q e o F' x a b c d)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v) :
    am_mul Q e o l a a ∧
      (∃ y, am_mul Q e o l b y ∧ am_mul Q e o r b y) ∧
      (∃ y, am_mul Q e o l c y ∧ am_mul Q e o u c y) ∧
      ∃ y, am_mul Q e o l d y ∧ am_mul Q e o v d y := by
  have rr' := an_sum_axis w am_unit am_unit two
  obtain ⟨y,rx,_⟩ := am_total w rr' x
  have ru' := am_closed w rr rr'
  have rv' := am_closed w ru ru'
  obtain ⟨_,rb,_⟩ := am_total w rr' b
  obtain ⟨_,uc,_⟩ := am_total w ru' c
  obtain ⟨_,vd,_⟩ := am_total w rv' d
  have input := particle_dilate_law w law rx rr ru rb uc vd
  obtain ⟨_,mul,_⟩ := gain x y z rx fx
  have rl := ad_axis w mul
  obtain ⟨_,la,_⟩ := am_total w rl a
  obtain ⟨_,lb,_⟩ := am_total w rl b
  obtain ⟨_,lc,_⟩ := am_total w rl c
  obtain ⟨_,ld,_⟩ := am_total w rl d
  have output := particle_output_law w kc two three sec law gain rx la lb lc ld
  obtain ⟨aa,bb,cc,dd⟩ := particle_law_unique w kc two three sec output input
  exact ⟨am_move w la am_refl am_refl aa,⟨_,am_move w lb am_refl am_refl bb,rb⟩,
    ⟨_,am_move w lc am_refl am_refl cc,uc⟩,⟨_,am_move w ld am_refl am_refl dd,vd⟩⟩

/-- Doubling the argument and doubling before evaluation must
    give the same response on the entire ray. A nonblank component
    therefore fixes the order, even beyond the four probe arguments. -/
theorem particle_cutoff (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (mode : SectionOrder Q e o K j) :
    SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  obtain ⟨F',sec,⟨x,z,fx,live⟩,power⟩ := mode
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  have rr' := an_sum_axis w am_unit am_unit two
  obtain ⟨y,rx,_⟩ := am_total w rr' x
  obtain ⟨l,_,pow,_,_⟩ := power r x y z rx fx
  obtain ⟨u,rr,_⟩ := am_total w rr' r
  obtain ⟨v,ru,_⟩ := am_total w rr' u
  obtain ⟨a0,a1,a2,a3⟩ := particle_gain_terms w kc two three sec (particle_power_gain w power pow)
    fx law rr ru
  exact particle_orders w two three rr ru pow live (law e x z am_one_left fx) a0 a1 a2 a3

#print axioms SectionPower
#print axioms SectionOrder
#print axioms SectionGain
#print axioms particle_power_gain
#print axioms particle_output_law
#print axioms particle_gain_terms
#print axioms particle_cutoff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
