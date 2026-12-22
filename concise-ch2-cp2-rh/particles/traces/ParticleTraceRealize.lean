import ParticleTraceExact
import ParticleTraceOblique
import ParticleTraceExtract
import ParticleTraceCubes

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

/-- Recover all four classes in one frame, the two motions preserving
    its mixed product, and a genuine superposition in this same frame. -/
theorem particle_trace_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      ∃ R' S', SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧
        TableAction L R' ∧ TableAction L S' ∧ (¬ Equivalent R' S') ∧
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
        (∀ x y, R' x y ↔ S' y x) ∧
        MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
        MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
        (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
        TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
        TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
        TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
        TraceGain Q e o R' S' W' h ∧
        MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
        MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g ∧
        D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
        (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) ∧
        (∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
          (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
          (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
        let J' := SectionAdd Q A' B'
        PowerSpace Q e o K r J' ∧ J' e e ∧ (¬ ResolvedLine Q e o K L J') ∧
        (¬ ∃ p, TraceGain Q e o R' S' J' p) ∧
        ∀ x y z i j k d v, R' x y → S' x z → J' x i → J' y j → J' z k →
          IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  obtain ⟨R',S',test,dual,cl,dl,back,inv,ne,fr,gr,fs,gs,unique⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨th,tf,tg,ta,tb,tc,td,tu,tv,tw,dr,ds,wr,ws⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  obtain ⟨power,live,unresolved,mixed⟩ := particle_trace_oblique w kc lp two three neg
    pair first ha.1 hb.1 ff fg test.1 dual.1 ta tb
  obtain ⟨de,we,axis,dw,wd⟩ := particle_trace_cubes w kc lp two three pair first
    ha.1.1 hc.1.1 hd.1.1 hw.1.1 ff gg fa gc
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,R',S',test,dual,cl,dl,ne,back,inv,fr,gr,fs,gs,unique,
    th,tf,tg,ta,tb,tc,td,tu,tv,tw,dr,ds,wr,ws,de,we,axis,dw,wd,?_,power,live,unresolved,mixed,
    particle_trace_extract w kc two three neg hb.1.1 ta tb⟩
  refine particle_trace_exact w kc lp two three neg opp test.1 dual.1 back inv (x:=x) ?_
  intro p atRow
  rcases atRow with (pr|pg)|(ph'|pe)
  · exact ⟨H',hh.1.1,hh.2.2,particle_trace_row w th pr⟩
  · exact ⟨A',ha.1.1,ha.2.2,particle_trace_row w ta pg⟩
  · exact ⟨D',hd.1.1,hd.2.2,particle_trace_row w td ph'⟩
  exact ⟨F',hf.1.1,hf.2.2,particle_trace_row w tf pe⟩

#print axioms particle_trace_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
