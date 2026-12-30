import BDrDrop
import BDrFour
import BPoSpan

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Only abscissas are shared. The witnesses inside each of the four
    original line relations may differ between equations. -/
def BDrLines (Q : X → X → Prop) (e o A B x u v a b c d : X) : Prop :=
  ¬ SameRow Q x u ∧ ¬ SameRow Q x v ∧ ¬ SameRow Q u v ∧
  ¬ SameRow Q a b ∧ ¬ SameRow Q c d ∧
  BULine Q e o A B x u a ∧ BULine Q e o A B x u b ∧
  BULine Q e o A B x v c ∧ BULine Q e o A B x v d

theorem bdr_rigid (w : rw_marked Q e o f M D P)
    (left : BDrLines Q e o A B x u v a b c d) (right : BDrLines Q e o E J x u v a b c d) :
    SameRow Q A E ∧ SameRow Q B J := by
  obtain ⟨xu,xv,uv,ab,cd,la,lb,lc,ld⟩ := left
  obtain ⟨_,_,_,_,_,ra,rb,rc,rd⟩ := right
  exact bdr_four w xu xv uv ab cd la lb lc ld ra rb rc rd

/-- A chord from x to a member of the smaller family cannot land
    inside that family unless x was already in it. -/
theorem bdr_out (w : rw_marked Q e o f M D P)
    (small : BUClosed Q e o A B C) (large : BUClosed Q e o A B H')
    (hx : H' x) (hu : H' u) (nx : ¬ C x) (cu : C u)
    (line : BULine Q e o A B x u a) : H' a ∧ ¬ C a :=
  ⟨large.2.2 x u a hx hu line,fun ca =>
    nx ((bpo_back w line ca).2 C small (fun _ h => h) cu)⟩

#print axioms BDrLines
#print axioms bdr_rigid
#print axioms bdr_out
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
