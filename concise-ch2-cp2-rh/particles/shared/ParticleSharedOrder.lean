import ParticleSharedCube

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Conjugating the endpoint exchanges the two nonidentity roots.
    Equality carries successors forward. Conjugacy reverses them. -/
theorem particle_shared_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (star : am_star Q e o m n) (mn : am_mul Q e o m n e)
    (F' G' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') →
    (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
      cycle A' B' C' → read A' B' C' →
      (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
      (mirror H' A' → mirror I' C' ∧ mirror J' B')) := by
  intro cycle read apart mirror six H' I' J' A' B' C' first hit second good
  constructor
  · intro same
    have ib := particle_mean_next kr first.2.2.2.1 second.2.2.2.1 same
    exact ⟨ib,particle_mean_next kr first.2.2.2.2.1 second.2.2.2.2.1 ib⟩
  rintro ⟨u,v,eu,ev,uv⟩
  obtain ⟨i,c,h,ei,ec,eh,mi,mc,_⟩ := six H' I' J' first hit
  obtain ⟨a,b,k,ea,eb,ek,_,mb,mk,_⟩ := six A' B' C' second good
  have ia := am_star_move w uv (particle_section_single w kc two three first.1.1 eu ei)
    (particle_section_single w kc two three second.1.1 ev ea)
  have nm := am_reverse w mn
  have na := particle_reassociate w nm mk am_one_left
  have nk := particle_reassociate w nm mb am_one_left
  have ck := ac_star_product w star ia mi na
  exact ⟨⟨c,k,ec,ek,ck⟩,⟨h,b,eh,eb,ac_star_product w star ck mc nk⟩⟩

#print axioms particle_shared_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
