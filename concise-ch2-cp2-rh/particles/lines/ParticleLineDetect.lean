import ParticleLineTurn
import ParticleLineLive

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

theorem particle_line_detect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i) (gain : MotionGain Q e o R' F' h) :
    ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ rpow_at Q e o i n h ∧
      AxisWeight Q e o K L n F' := by
  obtain ⟨a,b,c,d,_,_,_,_,chart,slots,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  have rh : Aligned Q e h := by
    obtain ⟨z,fz⟩ := (particle_span w kc two three sf.1 e).1
    exact ad_axis w (gain e e z z fix fz fz)
  obtain ⟨ha,hb,hc,hd⟩ := (particle_line_coeff w kc lp two three four order sf chart kr lr fix phase rh).mp gain
  have seen : ∃ n, ShellProjection Q e o j n ∧ rpow_at Q e o i n h := by
    rcases (particle_line_live w kc lp two three four order sf chart).mp live with na|nb|nc|nd
    · exact ⟨o,slots.1 na,ha na⟩
    · exact ⟨e,slots.2.1 nb,hb nb⟩
    · exact ⟨r,slots.2.2.1 nc,hc nc⟩
    exact ⟨t,slots.2.2.2 nd,hd nd⟩
  obtain ⟨n,report,pow⟩ := seen
  have cn := rpow_count pow
  have index := (particle_spectrum w kc two three).mpr (particle_slot_index w kc two three four order cn report)
  exact ⟨n,cn,report,pow,(particle_line_support w kc lp two three four order sf chart index).mpr
    ((particle_line_turn w kc lp two three four order sf chart kr lr fix turn phase index pow).mp gain)⟩

theorem particle_line_equiv (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    (UnitLine Q e o K L F' ↔ ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F') ∧
    ∀ i R', Turn Q e o i → TableAction K R' → TableAction L R' → R' e e → AxisPhase Q e o R' i →
      (UnitLine Q e o K L F' ↔ ∃ h, MotionGain Q e o R' F' h) := by
  have back : (∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F') → UnitLine Q e o K L F' := by
    rintro ⟨n,_,_,weight⟩ R' kr lr fix
    obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
    obtain ⟨h,_,gain⟩ := weight R' kr lr fix s phase
    exact ⟨h,gain⟩
  have read : ∀ i R', Turn Q e o i → TableAction K R' → TableAction L R' → R' e e →
      AxisPhase Q e o R' i → (∃ h, MotionGain Q e o R' F' h) →
      ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F' := by
    rintro i R' turn kr lr fix phase ⟨_,gain⟩
    obtain ⟨n,cn,report,_,weight⟩ :=
      particle_line_detect w kc lp two three four order sf live kr lr fix turn phase gain
    exact ⟨n,cn,report,weight⟩
  refine ⟨⟨?_,back⟩,fun i R' turn kr lr fix phase =>
    ⟨fun line => line R' kr lr fix,fun hit => back (read i R' turn kr lr fix phase hit)⟩⟩
  intro line
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨R',kr,lr,fix,phase⟩ := particle_line_quarter w kc lp turn
  exact read i R' turn kr lr fix phase (line R' kr lr fix)

theorem particle_line_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (first : SectionOrder Q e o K n) (second : SectionOrder Q e o K m)
    (wn : AxisWeight Q e o K L n F') (wm : AxisWeight Q e o K L m F') :
    SameRow Q n m := by
  obtain ⟨_,_,_,_,_,_,_,_,chart,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  obtain ⟨a,b,c,d⟩ := (particle_line_support w kc lp two three four order sf chart first).mp wn
  obtain ⟨A,B,C,D⟩ := (particle_line_support w kc lp two three four order sf chart second).mp wm
  rcases (particle_line_live w kc lp two three four order sf chart).mp live with x|x|x|x
  · exact am_trans (am_rev (a x)) (A x)
  · exact am_trans (am_rev (b x)) (B x)
  · exact am_trans (am_rev (c x)) (C x)
  exact am_trans (am_rev (d x)) (D x)

#print axioms particle_line_detect
#print axioms particle_line_equiv
#print axioms particle_line_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
