import BInComparison
import BInNested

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Read the same counts and signed totals with all the choices
    drawn from a single free adjoining over the original family. -/
def BInControl (Q : X → X → Prop) (e o n A B h q j : X) (C : X → Prop) (x : X) : Prop :=
  ∃ L V s t, BInNested Q e o A B n q j C x L V ∧ BVList Q e o A B j L ∧
    BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o n j t ∧
    (∀ a b, L a b → V a b) ∧
    (∀ a b, V a b → BUSpan Q e o A B C x a ∧ BPoFamily Q e o A B n q a ∧ BUFree Q e o A B C a) ∧
    BInComparison Q e o n A B h j t V

theorem bin_control (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hq : Whole Q e o q) (eq : BPEven Q e o n q) (reach : BInReach Q e o A B n q)
    (old : BUClosed Q e o A B C) (pole : BPoFamily Q e o A B n q x)
    (free : BUFree Q e o A B C x) (hj : rc_count Q e o j) :
    BInControl Q e o n A B h q j C x := by
  obtain ⟨L,V,s,t,steps,list,cube,st,pow,sub,inside⟩ :=
    bin_nested w two prime hA hB mask nh hq eq reach old pole free hj
  exact ⟨L,V,s,t,steps,list,cube,st,pow,sub,inside,
    bin_comparison w two prime hA hB mask nh cube st pow (fun a b hit => reach.1 a (inside a b hit).2.1)⟩

#print axioms BInControl
#print axioms bin_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
