import ParticleThirdReturn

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

/-- On a live quadratic, the same reading fixes the trace gain and
    the projection count. Cancelling that count determines the gain
    per report up to agreement of rows. -/
theorem particle_composition_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (jm : JointMode Q e o K R' S' r u F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) (tp : am_mul Q e o t p u) :
    ∀ q, CensusGain Q e o K R' S' F' q ↔ SameRow Q q p := by
  intro q
  refine (particle_third_census w kc two three jm.1 live).trans ?_
  constructor
  · rintro ⟨v,tq,gain⟩
    have other : JointMode Q e o K R' S' r v F' := ⟨jm.1,gain⟩
    have vu := (particle_joint_indices w kc two three ck dk other jm live).2
    exact (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tq tp).mpr vu
  intro qp
  exact ⟨u,am_move w tp am_refl (am_rev qp) am_refl,jm.2⟩

/-- Keep the original unit and the two primitive readings through
    every product. The two squares and the mixed product are live at
    the same point and use one pair of motions for all three tests. -/
theorem particle_composition_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g) :
    ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
      TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q n) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q n) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  obtain ⟨R',S',test,dual,_,_,back,_,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨_,_,_,ta,tb,tc,td,tu,tv,tw,_⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  exact ⟨x,H',F',G',A',B',C',D',U',V',W',R',S',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,test.1,dual.1,back,td,tu,tv,tw,
    particle_composition_gain w kc two three test.1 dual.1 ⟨ha.1,ta⟩ ⟨x,e,ha.2.2,am_one_live w⟩ tn,
    particle_composition_gain w kc two three test.1 dual.1 ⟨hb.1,tb⟩ ⟨x,e,hb.2.2,am_one_live w⟩ tp,
    particle_composition_gain w kc two three test.1 dual.1 ⟨hc.1,tc⟩ ⟨x,e,hc.2.2,am_one_live w⟩ tn⟩

#print axioms particle_composition_gain
#print axioms particle_composition_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
