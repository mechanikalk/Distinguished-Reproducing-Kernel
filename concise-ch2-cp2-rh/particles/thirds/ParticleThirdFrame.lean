import ParticleJointReturn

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

/-- Keep both squares and the mixed product in one frame. They read
    the unit at a common input. The same two motions give the squares
    equal trace gains and distinguish the mixed product. -/
theorem particle_third_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) :
    ∃ x R' S' F' G' A' B' C', TableAction K R' ∧ TableAction K S' ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ PairResolution Q e o F' G' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      A' x e ∧ B' x e ∧ C' x e ∧ JointMode Q e o K R' S' r g A' ∧
      JointMode Q e o K R' S' r r B' ∧ JointMode Q e o K R' S' r g C' := by
  obtain ⟨x,_,F',G',A',B',C',_,_,_,_,pair,_,all,hh,hf,hg,ha,hb,hc,_,_,_,_,
    ff,fg,gg,fa,fb,_,gc,_,gb⟩ := particle_line_ten w kc lp two three
  obtain ⟨R',S',test,dual,_,_,back,_,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨_,_,_,ta,tb,tc,_⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  exact ⟨x,R',S',F',G',A',B',C',test.1,dual.1,back,pair,ff,fg,gg,
    ha.2.2,hb.2.2,hc.2.2,⟨ha.1,ta⟩,⟨hb.1,tb⟩,⟨hc.1,tc⟩⟩

#print axioms particle_third_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
