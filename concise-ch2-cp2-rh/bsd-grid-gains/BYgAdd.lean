import BYgGather

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Add the same k new signed pairs to every list, even lists supplied
    after the prime. A recovered old position cannot collide with one
    of the new first coordinates. -/
theorem byg_add (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (eq : ∀ x y, BCeIn Q e o r x y → (H x y ↔ BUPoint Q e o A B x y))
    (sub : ∀ u v, C u → BCeIn Q e o r u v → BUPoint Q e o A B u v →
      BZkRead Q e o r H' (BUPoint Q e o A B) u)
    (list : BCuList Q e o A B k F)
    (all : ∀ x y, F x y → BCeIn Q e o r x y ∧ BZkRead Q e o r H' (BUPoint Q e o A B) x)
    (apart : ∀ x y, F x y → ¬ BZkBox Q e o A B C x) :
    BYgGain Q e o r c k H C H' := by
  apply (byg_gain w eq).mpr
  rintro n d _ _ nd ⟨T,inside,seen⟩
  have before := byg_list inside (fun x y hit => (seen x y hit).1)
  have disjoint : ∀ x y, F x y → BVFresh Q T x := by
    intro x y xy a b ab xa
    exact apart x y xy ⟨r,hr,ar,br,fun S first move line =>
      move a x ((seen a b ab).2 S first move line) (am_rev xa)⟩
  obtain ⟨U,joined,both⟩ := bsr_join w before list nd disjoint
  refine ⟨U,bce_candidates joined ?_,fun a b hit => ⟨bcu_points w joined a b hit,?_⟩⟩
  · intro a b hit
    rcases (both a b).mp hit with old|new
    · exact bce_member w inside old
    exact (all a b new).1
  rcases (both a b).mp hit with old|new
  · exact byg_sub sub (seen a b old).2
  exact (all a b new).2

#print axioms byg_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
