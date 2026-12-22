import ParticleTraceRead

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

/-- Under reversal of the input the constant and quadratic parts
    are fixed together. The linear and cubic parts reverse together. -/
theorem particle_trace_parity (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧ SectionGain Q e o A' g e ∧ SectionGain Q e o B' g g := by
  have combine : ∀ {U' V' : X → X → Prop} {h : X},
      SectionGain Q e o U' g h → SectionGain Q e o V' g h →
      SectionGain Q e o (SectionAdd Q U' V') g h := by
    rintro U' V' h gu gv x y z gx ⟨a,b,ua,vb,ab⟩
    obtain ⟨c,ha,uc⟩ := gu x y a gx ua
    obtain ⟨d,hb,vd⟩ := gv x y b gx vb
    obtain ⟨p,hz,_⟩ := am_total w (ad_axis w ha) z
    exact ⟨p,hz,c,d,uc,vd,ag_distrib w ab ha hb hz⟩
  obtain ⟨A',B',C',D',sa,sb,sc,sd,pa,pb,pc,pd,_,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have one := rpow_one w rg
  have sq := rpow_succ one two gg
  have cube := rpow_succ sq three (am_one_right w rg)
  exact ⟨SectionAdd Q A' C',SectionAdd Q B' D',
    fun _ col mul add eq => add _ _ (sa _ col mul add eq) (sc _ col mul add eq),
    fun _ col mul add eq => add _ _ (sb _ col mul add eq) (sd _ col mul add eq),sum,
    combine (particle_power_gain w pa (rpow_zero rg)) (particle_power_gain w pc sq),
    combine (particle_power_gain w pb one) (particle_power_gain w pd cube)⟩

#print axioms particle_trace_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
