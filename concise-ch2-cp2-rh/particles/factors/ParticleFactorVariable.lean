import ParticleFactorAgreement
import ParticleFactorExamples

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Remove only the observed origin value. Every nonconstant section
    admitting a split has exactly two such motions. Constants retain
    any complementary motion. -/
theorem particle_factor_variable (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    ∃ c J', H' o c ∧ SectionSpan Q e o (fun _ => True) K J' ∧ J' o o ∧
      (∀ x y z, J' x y → H' x z → IntrinsicSum Q c y z) ∧
      (∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K J' R') ∧
      ((∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧
      ((∀ x z, H' x z → SameRow Q z c) → ∃ R', SplitMotion Q K H' R') ∧
      ((∃ x z, H' x z ∧ ¬ SameRow Q z c) →
        ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L J') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
          SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o J' T' a) ∧
        ((∃ R', SplitMotion Q K H' R') → ∃ R' S',
          SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧ (¬ Equivalent R' S') ∧
          (∀ x y, R' x y ↔ S' y x) ∧
          ∀ Z', SplitMotion Q K H' Z' → Equivalent Z' R' ∨ Equivalent Z' S')) := by
  obtain ⟨c,J',hc,sj,center,shift,_⟩ := particle_square_center w kc two three sh
  have same := particle_factor_translate w kc two three sh sj shift
  have live : (∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o := by
    constructor
    · rintro ⟨x,z,hz,nz⟩
      obtain ⟨p,jp⟩ := (particle_span w kc two three sj x).1
      exact ⟨x,p,jp,fun po => nz (am_rev ((rc_add_zero w po).mp (shift x p z jp hz)))⟩
    rintro ⟨x,z,jz,nz⟩
    obtain ⟨p,hp⟩ := (particle_span w kc two three sh x).1
    exact ⟨x,p,hp,fun pc => nz ((an_group w).cancel (shift x z p jz hp)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2 pc)⟩
  refine ⟨c,J',hc,sj,center,shift,same,live,?_,?_⟩
  · intro constant
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨R',ck,_,back⟩,_⟩ :=
      particle_factor_examples w kc lp two three four
    exact ⟨R',ck,(particle_factor_read w kc two three sh).mpr
      (fun x y i j _ hi hj => am_trans (constant x i hi) (am_rev (constant y j hj))),back⟩
  intro varied
  have lj := live.mp varied
  have pass : (∃ R', SplitMotion Q K H' R') ↔ ∃ R', SplitMotion Q K J' R' :=
    ⟨fun ⟨R',h⟩ => ⟨R',(same R').mp h⟩,fun ⟨R',h⟩ => ⟨R',(same R').mpr h⟩⟩
  have read := pass.trans (particle_factor_recover w kc lp two three sj center lj)
  refine ⟨pass.trans (particle_factor_agreement w kc lp two three four sj center lj).1,read,?_⟩
  intro split
  obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ := read.mp split
  have test := fun R' => (same R').trans (particle_factor_multiple w kc two three sj pt.1 nz ratio R')
  obtain ⟨u,v,six⟩ := sixth_pair w
  obtain ⟨R',S',ok,ok',_,_,_,inv,apart,_,_,_,_,all⟩ :=
    particle_factor_complete w kc lp two three pair pt.1 prod six
  exact ⟨R',S',(test R').mpr ok,(test S').mpr ok',apart,inv,
    fun Z' hz => all Z' ((test Z').mp hz)⟩

#print axioms particle_factor_variable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
