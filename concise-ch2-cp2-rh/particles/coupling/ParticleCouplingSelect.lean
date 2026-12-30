import ParticleCouplingTest
import ParticleCouplingQuadratic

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

/-- The origin and square test in one argument and the simultaneous
    return test together force the orders of both arguments. -/
theorem particle_coupling_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (actions : ∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
      Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
        Equivalent R' (am_mul Q e o n)) :
    ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)) := by
  intro Φ
  constructor
  · rintro ⟨test,span,fix⟩
    have left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z) :=
      fun y => (particle_square_exact w kc two three (test y).1).mp (test y).2
    obtain ⟨ck,all⟩ := (actions (am_mul Q e o m)).mpr (.inr (.inl (fun _ _ => Iff.rfl)))
    have gain := particle_coupling_inverse w kc two three mn left (fix _ ck all)
    exact ⟨left,fun x =>
      (particle_coupling_quadratic w kc two three mm mn me ne diff _ (span x)).mp (gain x)⟩
  rintro ⟨left,right⟩
  refine ⟨fun y => ⟨(left y).1,
    (particle_square_exact w kc two three (left y).1).mpr (left y)⟩,
    fun x => (right x).1,?_⟩
  intro R' ck invis x y u v xu yv
  have keep : ∀ s, hs_cube Q e o s e → Equivalent R' (am_mul Q e o s) →
      ∀ z, Φ x y z ↔ Φ u v z :=
    fun s cube eq => particle_coupling_keep w kc two three left right cube
      ((eq x u).mp xu) ((eq y v).mp yv)
  rcases (actions R').mp ⟨ck,invis⟩ with eq|eq|eq
  · exact keep e ⟨e,am_one_left,am_one_left⟩ eq
  · exact keep m ⟨n,mm,mn⟩ eq
  have nn := am_compose w mm mn (am_one_right w (ad_axis w mm))
  exact keep n ⟨m,nn,am_reverse w mn⟩ eq

#print axioms particle_coupling_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
