import ParticleAlternatingDetect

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

/-- For each lifted weight the whole response is unique up to one
    scalar. The ratio is measured on the full table. -/
theorem particle_alternating_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (pw : PowerSpace Q e o K e W') (other : AreaProduct Q e o f Ψ W')
    (oi : SectionOrder Q e o K i) (ci : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (wi : JointWeight Q e o K L j Φ) (wj : JointWeight Q e o K L j Ψ) :
    ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
      ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d := by
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have nz := (particle_alternating_hit w kc two three pz law).mp live
  have wz := (particle_alternating_weight w kc lp two three pz law ci ij).mpr wi
  have ww := (particle_alternating_weight w kc lp two three pw other ci ij).mpr wj
  obtain ⟨d,ratio,_⟩ := particle_line_ratio w kc lp two three four one pz pw nz oi wz ww
  have all : ∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b := by
    intro x y a b xa xb
    obtain ⟨l,xy⟩ := wa_total w x y
    obtain ⟨m,zm⟩ := (particle_span w kc two three pz.1 y).1
    obtain ⟨n,wn⟩ := (particle_span w kc two three pw.1 y).1
    exact raq_cross w ((law x y l m a xy zm).mp xa) (ratio y m n zm wn)
      ((other x y l n b xy wn).mp xb)
  refine ⟨d,all,?_⟩
  intro c alt
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨m,wm⟩ := (particle_span w kc two three pw.1 y).1
  obtain ⟨l,xy⟩ := wa_total w x y
  obtain ⟨b,lm,_⟩ := am_total w (wa_aligned w xy) m
  have xb := (other x y l m b xy wm).mpr lm
  exact particle_action_cancel w na (alt x y a b xa xb) (all x y a b xa xb)

/-- No further value of the joint weight occurs in the inherited
    order spectrum. No weight is attributed to an arbitrary mixture. -/
theorem particle_alternating_indices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (pz : PowerSpace Q e o K e Z') (law : AreaProduct Q e o f Φ Z')
    (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (test : Coupling Q e o t K Φ) (oi : SectionOrder Q e o K i) :
    JointWeight Q e o K L i Φ ↔
      (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
      (SameRow Q i r ∧ JointWeight Q e o K L r Φ) := by
  constructor
  · intro wi
    obtain ⟨s,turn⟩ := turn_exists w
    obtain ⟨R',ck,cl,fix,phase⟩ := particle_line_quarter w kc lp turn
    obtain ⟨h,_,gain⟩ := wi R' ck cl fix s phase
    have detect := particle_alternating_detect w kc lp two three four pz law live turn ck cl fix phase
    rcases detect.mp ⟨h,gain⟩ with lo|hi
    · have oe : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
      exact .inl ⟨particle_alternating_single w kc lp two three test live oi oe wi lo,lo⟩
    have or' : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
    exact .inr ⟨particle_alternating_single w kc lp two three test live oi or' wi hi,hi⟩
  rintro (⟨ie,lo⟩|⟨ir,hi⟩) R' ck cl fix s phase
  · obtain ⟨h,pow,gain⟩ := lo R' ck cl fix s phase
    exact ⟨h,rpow_move w pow am_refl (am_rev ie) am_refl,gain⟩
  obtain ⟨h,pow,gain⟩ := hi R' ck cl fix s phase
  exact ⟨h,rpow_move w pow am_refl (am_rev ir) am_refl,gain⟩

#print axioms particle_alternating_ratio
#print axioms particle_alternating_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
