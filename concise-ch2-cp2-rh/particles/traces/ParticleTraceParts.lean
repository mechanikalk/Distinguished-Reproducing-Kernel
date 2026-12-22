import ParticleTraceSign
import ParticleTraceUnique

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

/-- Record the four equations after deriving the split. The test uses
    no parity, order, axis, particular product or motion orientation. -/
def TraceParts (Q : X → X → Prop) (e o r g h : X) (K : X → X → X → Prop)
    (R' S' F' A' B' C' D' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
  SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
  Equivalent F' (SectionAdd Q (SectionAdd Q A' B') (SectionAdd Q C' D')) ∧
  TraceGain Q e o R' S' A' r ∧ TraceGain Q e o R' S' B' g ∧
  TraceGain Q e o R' S' C' h ∧ TraceGain Q e o R' S' D' e

theorem particle_trace_parts (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' := by
  obtain ⟨G',H',sg,sh,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨A',B',sa,sb,ab,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
    neg am_one_left neg two sg even
  obtain ⟨C',D',sc,sd,cd,gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
    neg (sign_unit w neg) (an_swap w neg) (particle_trace_twice w neg two opp) sh odd
  refine ⟨A',B',C',D',sa,sb,sc,sd,?_,ga,gb,gc,gd⟩
  intro x z
  constructor
  · intro fx
    obtain ⟨a,b,ax,bx,sum⟩ := (eq x z).mp fx
    exact ⟨a,b,(ab x a).mp ax,(cd x b).mp bx,sum⟩
  intro added
  obtain ⟨a,b,ax,bx,sum⟩ := added
  exact (eq x z).mpr ⟨a,b,(ab x a).mpr ax,(cd x b).mpr bx,sum⟩

theorem particle_trace_span (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') :
    SectionSpan Q e o (fun _ => True) K (SectionAdd Q A' B') :=
  fun W col mul add eq => add _ _ (sa W col mul add eq) (sb W col mul add eq)

theorem particle_trace_parts_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (left : TraceParts Q e o r g h K R' S' F' A' B' C' D')
    (right : TraceParts Q e o r g h K R' S' F' U' V' W' Z') :
    Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z' := by
  obtain ⟨sa,sb,sc,sd,sum,ga,gb,gc,gd⟩ := left
  obtain ⟨su,sv,sw,sz,total,gu,gv,gw,gz⟩ := right
  have ab := particle_trace_span sa sb
  have cd := particle_trace_span sc sd
  have uv := particle_trace_span su sv
  have wz := particle_trace_span sw sz
  obtain ⟨even,odd⟩ := particle_trace_parity_unique w kc two three neg (an_distinct w neg)
    sf ab cd uv wz sum total
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sa ga).1 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sb gb).1 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sc gc).2 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sd gd).2 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv su gu).1 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sv gv).1 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sw gw).2 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sz gz).2 (.inr am_refl)))
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨au,bv⟩ := particle_trace_unique w kc two three ck dk rg ab sa sb su sv
    (fun _ _ => Iff.rfl) even ga gb gu gv
  exact ⟨au,bv,particle_trace_unique w kc two three ck dk he cd sc sd sw sz
    (fun _ _ => Iff.rfl) odd gc gd gw gz⟩

#print axioms TraceParts
#print axioms particle_trace_parts
#print axioms particle_trace_span
#print axioms particle_trace_parts_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
