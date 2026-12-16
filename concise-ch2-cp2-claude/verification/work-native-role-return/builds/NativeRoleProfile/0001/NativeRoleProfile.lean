import NativeWholeBook

/-! Compare labels by all their occurrences. A point that never labels an entry is left alone. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def LabelUse (K : X → X → X → Prop) (x : X) := ∃ a b, K a b x

def CoLabel (K : X → X → X → Prop) (x y : X) :=
  ∀ a b, K a b x ↔ K a b y

def Role (K : X → X → X → Prop) (x y : X) :=
  x=y ∨ LabelUse K x ∧ CoLabel K x y

theorem Role.refl (K : X → X → X → Prop) (x : X) : Role K x x := .inl rfl

theorem Role.same (r : Role K x y) : CoLabel K x y := by
  rcases r with rfl|⟨_,k⟩
  · exact fun _ _ => Iff.rfl
  exact k

theorem Role.symm (r : Role K x y) : Role K y x := by
  rcases r with rfl|⟨⟨a,b,h⟩,k⟩
  · exact .inl rfl
  exact .inr ⟨⟨a,b,(k a b).mp h⟩,fun i j => (k i j).symm⟩

theorem Role.trans (r : Role K x y) (s : Role K y z) : Role K x z := by
  rcases r with rfl|⟨use,k⟩
  · exact s
  exact .inr ⟨use,fun i j => (k i j).trans (s.same i j)⟩

theorem Role.unique (r : Role K x y) (only : ∀ a b u v, K a b u → K a b v → u=v) : x=y := by
  rcases r with eq|⟨⟨a,b,h⟩,k⟩
  · exact eq
  exact only a b x y h ((k a b).mp h)

#print axioms LabelUse
#print axioms CoLabel
#print axioms Role
#print axioms Role.refl
#print axioms Role.same
#print axioms Role.symm
#print axioms Role.trans
#print axioms Role.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
