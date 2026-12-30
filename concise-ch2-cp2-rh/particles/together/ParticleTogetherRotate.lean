import ParticleTogetherTest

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

/-- Transport the product equation once around the cycle.
    Moving back through S supplies the last output with its actual name. -/
theorem particle_together_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (dual : ∀ x y u v a, S' x u → S' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p) :
    TableAction K (AreaOutput Q e o f I') ∧
    ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' x p := by
  refine ⟨(particle_turns_cycle w kc lp two three kr ks inv area pi ih kh).1,?_⟩
  intro x u p xu up
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨v,uv'⟩ := kr.total u
  obtain ⟨q,pq⟩ := kr.total p
  have yv := particle_closure_move w kc lp kr ks inv area ji xy uv' xu
  have vq := particle_closure_move w kc lp kr ks inv area ih uv' pq up
  have back : SectionMove S' J' H' := fun {x y} s z => (hj ((inv y x).mpr s) z).symm
  exact particle_closure_move w kc lp ks kr (fun x y => (inv y x).symm) dual back
    ((inv x y).mp xy) ((inv p q).mp pq) (uv y v q yv vq)

#print axioms particle_together_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
