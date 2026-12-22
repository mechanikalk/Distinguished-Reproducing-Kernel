import ParticlePartnerReturn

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

/-- Enumerate the domain supplied by thermal reports. The
    ten possibilities concern pairs of observed rows only. -/
theorem particle_line_domain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (j n : X) :
    (SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ↔
      (SameRow Q j o ∧ SameRow Q n o) ∨
      (SameRow Q j e ∧ (SameRow Q n o ∨ SameRow Q n e)) ∨
      (SameRow Q j r ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r)) ∨
      (SameRow Q j t ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r ∨ SameRow Q n t))) := by
  have oe' := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have oe := roc_next w (an_swap w oe')
  have er := roc_next w two
  have rt := roc_next w three
  have tk := roc_next w four
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w oe et
  have ok := ro_trans w ot tk
  have ek := ro_trans w et tk
  have rk := ro_trans w rt tk
  have bad : ∀ {a b}, ShellProjection Q e o j n → SameRow Q j a → SameRow Q n b →
      ro_less Q e o a b → False := by
    intro a b rep ja nb lt
    have le := ((thermal_projection_iff w).mp rep).2
    exact ro_strict w (thermal_le_lt w le (ro_lt_rows w lt (am_rev ja) (am_rev nb))) am_refl
  constructor
  · rintro ⟨order,cn,rep⟩
    have cases := particle_slot_index w kc two three four order cn rep
    rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
    · refine .inl ⟨jo,?_⟩
      rcases cases with no|ne|nr|nt
      · exact no
      · exact (bad rep jo ne oe).elim
      · exact (bad rep jo nr or').elim
      exact (bad rep jo nt ot).elim
    · refine .inr (.inl ⟨je,?_⟩)
      rcases cases with no|ne|nr|nt
      · exact .inl no
      · exact .inr ne
      · exact (bad rep je nr er).elim
      exact (bad rep je nt et).elim
    · refine .inr (.inr (.inl ⟨jr,?_⟩))
      rcases cases with no|ne|nr|nt
      · exact .inl no
      · exact .inr (.inl ne)
      · exact .inr (.inr nr)
      exact (bad rep jr nt rt).elim
    exact .inr (.inr (.inr ⟨jt,cases⟩))
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have build : ∀ {a b h}, rc_count Q e o a → rc_count Q e o b → IntrinsicSum Q e a h →
      ro_less Q e o a k → ro_less Q e o b h → SameRow Q j a → SameRow Q n b →
      SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n := by
    intro a b h ca cb step ak bh ja nb
    have cj := count_move w ca (am_rev ja)
    have cn := count_move w cb (am_rev nb)
    have ej := (ag_rows w am_refl ja am_refl).mpr step
    exact ⟨(particle_order_range w kc two three four).mpr ⟨cj,ro_lt_rows w ak (am_rev ja) am_refl⟩,
      cn,(thermal_projection_count w cj cn ej).1.mpr (ro_lt_rows w bh (am_rev nb) am_refl)⟩
  rintro (⟨jo,no⟩ | ⟨je,ne⟩ | ⟨jr,nr⟩ | ⟨jt,nt⟩)
  · exact build co co oe' ok oe jo no
  · rcases ne with no|ne
    · exact build ce co two ek or' je no
    exact build ce ce two ek er je ne
  · rcases nr with no|ne|nr
    · exact build cr co (an_swap w three) rk ot jr no
    · exact build cr ce (an_swap w three) rk et jr ne
    exact build cr cr (an_swap w three) rk rt jr nr
  rcases nt with no|ne|nr|nt
  · exact build ct co (an_swap w four) tk ok jt no
  · exact build ct ce (an_swap w four) tk ek jt ne
  · exact build ct cr (an_swap w four) tk rk jt nr
  exact build ct ct (an_swap w four) tk tk jt nt

#print axioms particle_line_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
