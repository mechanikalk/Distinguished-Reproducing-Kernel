import ParticleClosureMove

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

/-- Conjugation by the complementary motion carries both the
    square law and the ordered product to the next starting point. -/
theorem particle_closure_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) :
    (∀ a u s, AreaOutput Q e o f I' a u → AreaOutput Q e o f I' u s → am_mul Q e o t a s) ∧
    ∀ x y p u, AreaOutput Q e o f J' x y → AreaOutput Q e o f I' y p →
      AreaOutput Q e o f H' x u → am_mul Q e o h u p := by
  obtain ⟨_,_,_,scalar⟩ := hs_action_linear w kc lp dk
  constructor
  · intro a u s au us
    obtain ⟨b,ab⟩ := ck.total a
    obtain ⟨v,uv⟩ := ck.total u
    obtain ⟨l,sl⟩ := ck.total s
    have bv := particle_closure_move w kc lp ck dk inv area ih ab uv au
    have vl := particle_closure_move w kc lp ck dk inv area ih uv sl us
    exact scalar ((inv a b).mp ab) ((inv s l).mp sl) (square b v l bv vl)
  intro x y p u xy yp xu
  obtain ⟨A,xa⟩ := ck.total x
  obtain ⟨B,yb⟩ := ck.total y
  obtain ⟨C,pc⟩ := ck.total p
  obtain ⟨D,ud⟩ := ck.total u
  have ab := particle_closure_move w kc lp ck dk inv area ji xa yb xy
  have bc := particle_closure_move w kc lp ck dk inv area ih yb pc yp
  have ad := particle_closure_move w kc lp ck dk inv area hj xa ud xu
  exact scalar ((inv u D).mp ud) ((inv p C).mp pc) (product A B C D ab bc ad)

#print axioms particle_closure_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
