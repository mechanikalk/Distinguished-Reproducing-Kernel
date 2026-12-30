import ParticleFactorAxis
import ParticleFactorCancel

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

theorem particle_factor_total (w : rw_marked Q e o f M D₀ P)
    (label : ∀ x a, F' x a ↔ ap_value Q e o x u a) : ∀ x, ∃ a, F' x a := by
  intro x
  obtain ⟨a,xa,_⟩ := ap_total w x u
  exact ⟨a,(label x a).mpr xa⟩

theorem particle_factor_swap (w : rw_marked Q e o f M D₀ P)
    (label : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (prod : SectionProduct Q e o F' G' H') : SectionProduct Q e o G' F' H' :=
  fun x i j k gi fj hk => aq_comm w (prod x j i k fj gi hk) ((label x i).mp gi).1

/-- At a zero of the first reading, one of the alternative factors
    must vanish. Only this one factor has to be matched on that axis. -/
theorem particle_factor_exact (w : rw_marked Q e o f M D₀ P)
    (basis : PlaneFrame Q e o e u i)
    (pu : ap_value Q e o p p e) (qu : ap_value Q e o q q e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (left : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (right : ∀ x a, B' x a ↔ ap_value Q e o x q a)
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H') :
    SectionProduct Q e o A' B' H' ↔
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b) := by
  have ft := particle_factor_total w first
  have gt := particle_factor_total w second
  constructor
  · intro alt
    obtain ⟨z,hz⟩ := total i
    obtain ⟨y,gy⟩ := gt i
    have zero := (first i o).mpr (ap_swap w basis.2.2.2 am_star_zero)
    have zo := (am_zero w (prod i o y z zero gy hz)).mpr (.inl am_refl)
    obtain ⟨m,am'⟩ := particle_factor_total w left i
    obtain ⟨n,bn⟩ := particle_factor_total w right i
    rcases (am_zero w (alt i m n z am' bn hz)).mp zo with mo|no
    · have blank := (left i o).mpr (ap_compat w ((left i m).mp am') am_refl am_refl mo)
      obtain ⟨a,⟨b,star,ab⟩,ratio⟩ := particle_factor_axis w basis first left pu blank
      exact .inl ⟨a,b,star,ab,ratio,particle_factor_cancel w basis.2.1 first second left right
        total prod alt ab ratio⟩
    have blank := (right i o).mpr (ap_compat w ((right i n).mp bn) am_refl am_refl no)
    obtain ⟨a,⟨b,star,ab⟩,ratio⟩ := particle_factor_axis w basis first right qu blank
    exact .inr ⟨a,b,star,ab,ratio,particle_factor_cancel w basis.2.1 first second right left
      total prod (particle_factor_swap w right alt) ab ratio⟩
  rintro (⟨a,b,_,ab,fa,gb⟩|⟨a,b,_,ab,fb,ga⟩)
  · exact particle_factor_keep w ft gt prod ab fa gb
  exact particle_factor_swap w left (particle_factor_keep w ft gt prod ab fb ga)

/-- Only individual completions are required, including when both
    factors are on the same line or their labels are oblique. -/
theorem particle_factor_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (other : ∃ C', PairResolution Q e o A' C') (last : ∃ D', PairResolution Q e o B' D') :
    SectionProduct Q e o A' B' H' ↔
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b) := by
  obtain ⟨_,f1⟩ := left
  obtain ⟨_,g1⟩ := right
  obtain ⟨_,a1⟩ := other
  obtain ⟨_,b1⟩ := last
  obtain ⟨_,_,basis,lf,_⟩ := (particle_resolution_labels w kc lp).mp f1
  obtain ⟨_,_,_,lg,_⟩ := (particle_resolution_labels w kc lp).mp g1
  obtain ⟨_,_,pu,la,_⟩ := (particle_resolution_labels w kc lp).mp a1
  obtain ⟨_,_,qu,lb,_⟩ := (particle_resolution_labels w kc lp).mp b1
  exact particle_factor_exact w basis pu.2.1 qu.2.1 lf lg la lb total prod

#print axioms particle_factor_total
#print axioms particle_factor_swap
#print axioms particle_factor_exact
#print axioms particle_factor_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
