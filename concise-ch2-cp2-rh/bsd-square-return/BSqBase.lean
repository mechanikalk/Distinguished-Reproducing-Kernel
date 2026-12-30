import BGbReturn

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

/-- The two original totals at one endpoint, in the same units as BGbCheck. -/
def BSqCheck (Q : X → X → Prop) (e o m v u n : X) (F : X → X → Prop) : Prop :=
  ∀ x t a z r s, BOTotal Q e o F n x → BOTotal Q e o (BAOnes Q e) n t →
    am_mul Q e o u x a → am_mul Q e o v t z →
    IntrinsicSum Q a z r → am_mul Q e o m r s → Box Q e o s t

/-- Keep the second output s of BARead as well as the number of hits.
    q and v will be the two fixed powers at the chosen prime. -/
def BSqAt (Q : X → X → Prop) (e o A B m q v k p n s : X) (F G : X → X → Prop) : Prop :=
  ∃ a d b u, BARead Q e o A B p F a s ∧ IntrinsicSum Q a e d ∧
    IntrinsicSum Q d k b ∧ am_mul Q e o b q u ∧
    BSqCheck Q e o m v u n
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))

#print axioms BSqCheck
#print axioms BSqAt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
