import ParticleFactorSelect
import ParticleFactorUnique
import ParticleFactorPeriod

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

theorem particle_factor_flip (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') : PairResolution Q e o G' F' := by
  obtain ⟨u,v,⟨ne,uu,vv,uv⟩,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  exact (particle_resolution_labels w kc lp).mpr
    ⟨v,u,⟨ne,vv,uu,ap_swap w uv am_star_zero⟩,second,first⟩

/-- Both reciprocal motions occur. For any fixed unit and product
    their graphs are exhaustive, with no choice of an orientation. -/
theorem particle_factor_complete (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (ph : SixthPair Q e o a b) :
    ∃ R' S', SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧
      TableAction L R' ∧ TableAction L S' ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ x y, R' x y ↔ S' y x) ∧ (¬ Equivalent R' S') ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      ∀ T', SplitMotion Q K H' T' → Equivalent T' R' ∨ Equivalent T' S' := by
  obtain ⟨R',ck,cl,fr,gr⟩ := particle_factor_realize w kc lp two three pair ph
  obtain ⟨S',dk,dl,fs,gs⟩ := particle_factor_realize w kc lp two three pair (sixth_reverse w ph)
  have back := particle_factor_sum w kc lp pair ph fr gr fs gs
  have pres : SectionMove R' H' H' := particle_factor_preserve w kc two three pair sh prod ph.2.2 fr gr
  have other : SectionMove S' H' H' := particle_factor_preserve w kc two three pair sh prod (am_reverse w ph.2.2) fs gs
  refine ⟨R',S',⟨ck,pres,S',dk,back⟩,⟨dk,other,R',ck,fun x y z xy xz =>
    an_swap w (back x z y xz xy)⟩,cl,dl,back,particle_factor_inverse w kc lp ck dk back,
    particle_factor_apart w kc lp pair ph ck fr fs,fr,gr,fs,gs,?_⟩
  rintro T' ⟨tk,keep,U',uk,sum⟩
  obtain ⟨_,c,d,six,ft,gt,_⟩ := particle_factor_select w kc lp ⟨_,pair⟩
    ⟨_,particle_factor_flip w kc lp pair⟩ (fun x => (particle_span w kc two three sh x).1)
    prod tk uk sum keep
  rcases (particle_factor_six w ph).2.2.2.2 c d six with ⟨ca,db⟩|⟨cb,da⟩
  · exact .inl (particle_factor_unique w kc lp pair tk ck ft gt fr gr ca db)
  exact .inr (particle_factor_unique w kc lp pair tk dk ft gt fs gs cb da)

theorem particle_factor_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H') :
    (∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G' := by
  constructor
  · rintro ⟨R',ck,pres,S',dk,back⟩
    exact (particle_factor_select w kc lp left right (fun x => (particle_span w kc two three sh x).1)
      prod ck dk back pres).1
  intro pair
  obtain ⟨a,b,ph⟩ := sixth_pair w
  obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair sh prod ph
  exact ⟨R',test⟩

#print axioms particle_factor_flip
#print axioms particle_factor_complete
#print axioms particle_factor_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
