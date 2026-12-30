import ParticleTraceChoice
import ParticleTraceInherit
import ParticleTraceDistinct
import ParticleTraceSplit
import ParticleTraceParity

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

theorem particle_trace_twice (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (two : IntrinsicSum Q e e r) (opp : IntrinsicSum Q r h o) :
    IntrinsicSum Q g g h := by
  obtain ⟨u,gg⟩ := (an_group w).reversible.toProbeSum.total g g
  exact (ag_rows w am_refl am_refl (an_unique w (raq_neg_add w neg neg two gg) opp)).mp gg

/-- The even and odd parts of a common response inherit it. On any
    live value of either part the response has one of two possible rows. -/
theorem particle_trace_restrict (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (even : SectionGain Q e o A' g e) (odd : SectionGain Q e o B' g g)
    (hf : TraceGain Q e o R' S' F' p) :
    (∀ x a, A' x a → (¬ SameRow Q a o) → SameRow Q p r ∨ SameRow Q p g) ∧
    (∀ x b, B' x b → (¬ SameRow Q b o) → SameRow Q p h ∨ SameRow Q p e) := by
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨ha,hb⟩ := particle_trace_inherit w kc lp two three neg (an_distinct w neg)
    ck dk sf sa sb eq even odd hf
  constructor
  · obtain ⟨_,_,sc,sd,eq',gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
      neg am_one_left neg two sa even
    intro x a ax live
    exact particle_trace_choice w kc two three ck dk rg sa sc sd eq' gc gd ha ax live
  obtain ⟨_,_,sc,sd,eq',gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
    neg (sign_unit w neg) (an_swap w neg) (particle_trace_twice w neg two opp) sb odd
  intro x b bx live
  exact particle_trace_choice w kc two three ck dk he sb sc sd eq' gc gd hb bx live

/-- Every live compact reading with a single trace response belongs to
    the resulting list, even when no power, product or frame is given. -/
theorem particle_trace_only (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (hf : TraceGain Q e o R' S' F' p) (fx : F' x u) (live : ¬ SameRow Q u o) :
    (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) := by
  obtain ⟨A',B',sa,sb,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨left,right⟩ := particle_trace_restrict w kc lp two three neg opp ck dk back inv
    sf sa sb eq even odd hf
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x u).mp fx
  rcases ro_cases w a with ao|na
  · exact .inr (right x b bx (fun bo => live (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)))
  exact .inl (left x a ax na)

#print axioms particle_trace_twice
#print axioms particle_trace_restrict
#print axioms particle_trace_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
