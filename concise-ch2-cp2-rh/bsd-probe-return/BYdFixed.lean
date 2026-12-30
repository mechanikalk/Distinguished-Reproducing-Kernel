import BYdRead
import BYdBound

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

/-- The original square comparison applied directly to one marked reading. -/
def BYdSmall (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n u, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BMvRead Q e o A B p i F G n u → BEBox Q e o k e n u

/-- An actual scan cannot be treated as an adjustable square test. -/
theorem byd_fixed (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e j) (odd : ¬ SameRow Q p j)
    (read : BARead Q e o A B p F c r) (ci : IntrinsicSum Q c i d)
    (da : IntrinsicSum Q d a p) (box : Box Q e o a p) :
    BOThin Q e o G ↔ BYdSmall Q e o A B p i F G := by
  have ha := be_integer w box
  obtain ⟨H,out,rel⟩ := be_square_supply w data hp.1 hp.2.1 ha
  have same := fun {n u} => byd_read (n:=n) (u:=u) w data hp read ci da ha out rel
  refine (be_invert w data out hp two odd box rel).trans ((be_after w).trans ?_)
  constructor
  · intro small k hk nk
    obtain ⟨b,hb,tail⟩ := small k hk nk
    exact ⟨b,hb,fun n u hn nn bn obs => tail n u hn nn bn ((same hn nn).mp obs)⟩
  intro small k hk nk
  obtain ⟨b,hb,tail⟩ := small k hk nk
  exact ⟨b,hb,fun n u hn nn bn obs => tail n u hn nn bn ((same hn nn).mpr obs)⟩

#print axioms BYdSmall
#print axioms byd_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
