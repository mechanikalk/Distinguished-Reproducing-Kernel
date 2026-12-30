import BFExact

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Two classes become indistinguishable upon forgetting the
    trace-square answer. Either representative then serves for the
    comparison with every point of the curve. -/
theorem bf_join {A B C D' E F P' R' : Prop}
    (compare : P' ↔ (A ↔ E) ∧ (B ↔ F)) (other : R' ↔ (C ↔ E) ∧ (D' ↔ F))
    (flip : (A ∧ ¬ C) ∨ (¬ A ∧ C)) (same : B ↔ D') (cases : E ∨ ¬ E) :
    (B ↔ F) ↔ P' ∨ R' := by
  constructor
  · intro yes
    rcases flip with ⟨a,nc⟩|⟨na,c⟩
    · rcases cases with u|nu
      · exact .inl (compare.mpr ⟨⟨fun _ => u,fun _ => a⟩,yes⟩)
      exact .inr (other.mpr ⟨⟨fun h => (nc h).elim,fun h => (nu h).elim⟩,same.symm.trans yes⟩)
    rcases cases with u|nu
    · exact .inr (other.mpr ⟨⟨fun _ => u,fun _ => c⟩,same.symm.trans yes⟩)
    exact .inl (compare.mpr ⟨⟨fun h => (na h).elim,fun h => (nu h).elim⟩,yes⟩)
  rintro (left|right)
  · exact (compare.mp left).2
  exact same.trans (other.mp right).2

/-- On each line from the rational vertical zero the trace test
    reverses, while the contact or anchor test is unchanged. -/
theorem bf_flip
    (one : BFTable Q e o a n c W x U T) (two : BFTable Q e o a n c W z V R)
    (cover : BFCover Q e o a n c W x T)
    (pair : BFExchange Q e o a n c W x z) :
    ((BPSquare Q e o T ∧ ¬ BPSquare Q e o R) ∨ (¬ BPSquare Q e o T ∧ BPSquare Q e o R)) ∧
    (BFEven Q e o n c W x U ↔ BFEven Q e o n c W z V) := by
  rcases cover with ⟨sq,h|h⟩|⟨ns,h|h⟩
  · obtain ⟨no,yes⟩ := two.2.2.1.mp (pair.2.2.2.1.mpr h)
    exact ⟨.inl ⟨sq,no⟩,fun _ => yes,fun _ => (one.1.mp h).2⟩
  · obtain ⟨no,neg⟩ := two.2.2.2.mp (pair.2.1.mp h)
    exact ⟨.inl ⟨sq,no⟩,fun u => ((one.2.1.mp h).2 u).elim,fun v => (neg v).elim⟩
  · obtain ⟨yes,pos⟩ := two.1.mp (pair.2.2.1.mp h)
    exact ⟨.inr ⟨ns,yes⟩,fun _ => pos,fun _ => (one.2.2.1.mp h).2⟩
  obtain ⟨yes,neg⟩ := two.2.1.mp (pair.1.mp h)
  exact ⟨.inr ⟨ns,yes⟩,fun u => ((one.2.2.2.mp h).2 u).elim,fun v => (neg v).elim⟩

/-- Each pair of classes is obtained from the actual chord through
    the rational vertical zero. At the vertical zero itself use a
    tangent residual, giving an affine representative of its partner. -/
def BFOrbit (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n c W : X) : Prop :=
  ∀ x U T, ZRational Q e o x → ZRational Q e o U → FibrePoint Q e o c x U →
    BPTrace Q e o K L i p x T →
    ∃ z V R, ZRational Q e o z ∧ ZRational Q e o V ∧ FibrePoint Q e o c z V ∧
      BPTrace Q e o K L i p z R ∧
      ((SameRow Q x W ∧ BPFromContact Q e o c z) ∨
        (¬ SameRow Q x W ∧ BPMatch Q e o n x U z V)) ∧
      ¬ BSRelated Q e o n c x U z V ∧
      ((BPSquare Q e o T ∧ ¬ BPSquare Q e o R) ∨ (¬ BPSquare Q e o T ∧ BPSquare Q e o R)) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W z V) ∧
      ∀ y Y, ZRational Q e o y → ZRational Q e o Y → FibrePoint Q e o c y Y →
        ((BFEven Q e o n c W x U ↔ BFEven Q e o n c W y Y) ↔
          BSRelated Q e o n c x U y Y ∨ BSRelated Q e o n c z V y Y)

#print axioms bf_join
#print axioms bf_flip
#print axioms BFOrbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
