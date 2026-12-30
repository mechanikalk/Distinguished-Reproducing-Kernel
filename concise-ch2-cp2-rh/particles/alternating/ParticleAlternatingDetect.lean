import ParticleAlternatingGain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_alternating_hit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z') :
    (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o := by
  constructor
  · rintro ⟨x,y,z,pz',nz⟩
    obtain ⟨a,xy⟩ := wa_total w x y
    obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 y).1
    have az := (law x y a b z xy zb).mp pz'
    exact ⟨y,b,zb,fun bo => nz (am_congr w az (am_zero_right w (ad_axis w az)) am_refl bo)⟩
  rintro ⟨y,b,zb,nb⟩
  have ny := fun yo => nb (particle_alternating_zero w kc two three pz zb yo)
  obtain ⟨x,a,xy,na⟩ := particle_alternating_live w ny
  obtain ⟨z,az,_⟩ := am_total w (wa_aligned w xy) b
  exact ⟨x,y,z,(law x y a b z xy zb).mpr az,aq_live w az na nb⟩

/-- One actual quarter turn detects whether the response has a weight
    under every motion fixing the unit. Its two possibilities come from
    the projection reports for order one. -/
theorem particle_alternating_detect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (turn : Turn Q e o s) (ck : TableAction K R') (cl : TableAction L R')
    (fix : R' e e) (phase : AxisPhase Q e o R' s) :
    (∃ h, JointGain Q e o R' Φ h) ↔
      JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ := by
  constructor
  · rintro ⟨h,gain⟩
    have nz := (particle_alternating_hit w kc two three pz law).mp live
    obtain ⟨a,za⟩ := (particle_span w kc two three pz.1 e).1
    have diag := (law e e o a o (wa_self w e) za).mpr am_zero_left
    have rh := ad_axis w (gain e e e e o o fix fix diag diag)
    obtain ⟨d,_,sd⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
    obtain ⟨c,dh,_⟩ := am_total w (ad_axis w (am_reverse w sd)) h
    have sc := particle_reassociate w sd dh am_one_left
    have det := particle_alternating_phase w kc lp ck fix phase
    have act := (particle_alternating_gain w kc lp two three pz law ck det (am_closed w dh rh) sc).mpr gain
    have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
    obtain ⟨i,ci,rep,_,weight⟩ := particle_line_detect w kc lp two three four one pz nz ck cl fix turn phase act
    have cases : SameRow Q i o ∨ SameRow Q i e := by
      rcases (particle_line_domain w kc two three four e i).mp ⟨one,ci,rep⟩ with h|h|h|h
      · exact (am_one_live w h.1).elim
      · exact h.2
      · exact (ro_strict w (roc_next w two) h.1).elim
      exact (ro_strict w (ro_trans w (roc_next w two) (roc_next w three)) h.1).elim
    have move : ∀ j, SameRow Q i j → AxisWeight Q e o K L j Z' := by
      intro j ij T' tk tl te p tp
      obtain ⟨b,pow,gb⟩ := weight T' tk tl te p tp
      exact ⟨b,rpow_move w pow am_refl ij am_refl,gb⟩
    rcases cases with io|ie
    · have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      exact .inl ((particle_alternating_weight w kc lp two three pz law (rc_null am_refl) oe).mp (move o io))
    exact .inr ((particle_alternating_weight w kc lp two three pz law (count_one w) two).mp (move e ie))
  rintro (low|high)
  · obtain ⟨h,_,gain⟩ := low R' ck cl fix s phase
    exact ⟨h,gain⟩
  obtain ⟨h,_,gain⟩ := high R' ck cl fix s phase
  exact ⟨h,gain⟩

/-- The quarter turn separates every pair of attained exponents. -/
theorem particle_alternating_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (test : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (oi : SectionOrder Q e o K i) (oj : SectionOrder Q e o K j)
    (wi : JointWeight Q e o K L i Φ) (wj : JointWeight Q e o K L j Φ) : SameRow Q i j := by
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨s,turn⟩ := turn_exists w
  obtain ⟨R',ck,cl,fix,phase⟩ := particle_line_quarter w kc lp turn
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨v,yv⟩ := ck.total y
  obtain ⟨b,ub⟩ := (particle_span w kc two three (test.2.1 u) v).1
  obtain ⟨c,pc,gc⟩ := wi R' ck cl fix s phase
  obtain ⟨d,pd,gd⟩ := wj R' ck cl fix s phase
  exact (particle_phase_distinct w kc two three turn oi oj pc pd).mp
    (particle_action_cancel w na (gc x y u v a b xu yv xa ub) (gd x y u v a b xu yv xa ub))

#print axioms particle_alternating_hit
#print axioms particle_alternating_detect
#print axioms particle_alternating_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
