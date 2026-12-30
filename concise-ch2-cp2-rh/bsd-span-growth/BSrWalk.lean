import BSrBlock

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

def BSrPoles (Q : X → X → Prop) (e o A B t x : X) : Prop :=
  BULive Q e o A B x ∧
  ∀ p, CountPrime Q e o p → CountDvd Q e o p t → BPoAt Q e o p p x

/-- Each new class contains one representative and the secants from
    the old list. The smaller list uses a subset of the very same
    representatives. No power or signed rate is specified. -/
def BSrLevel (Q : X → X → Prop) (e o A B t m : X) (C : X → Prop)
    (x a b : X) (T U : X → X → Prop) (s r : X) (R V : X → X → Prop) : Prop :=
  ∃ k l d g I J,
    IntrinsicSum Q k e t ∧ IntrinsicSum Q l e m ∧
    IntrinsicSum Q a e d ∧ IntrinsicSum Q b e g ∧
    BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
    BVList Q e o A B l J ∧ (∀ u v, J u v → I u v) ∧
    BCuList Q e o A B s R ∧ BCuList Q e o A B r V ∧
    (∀ u v, T u v → R u v) ∧ (∀ u v, U u v → V u v) ∧ (∀ u v, V u v → R u v) ∧
    (∀ u v, R u v → BUSpan Q e o A B C x u ∧ BSrPoles Q e o A B t u) ∧
    BSrBlocks Q e o A B d C T I R ∧ BSrBlocks Q e o A B g C U J V ∧
    (∃ u v p q, I u v ∧ I p q ∧ ¬ SameRow Q u p ∧ BUSpan Q e o A B C u p) ∧
    (∀ u v, I u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y T z t → R z t) ∧
    (∀ u v, J u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y U z t → V z t)

/-- Keep the whole preceding span and both preceding lists fixed when
    testing any new member of this extension. -/
def BSrWalk (Q : X → X → Prop) (e o A B t m i : X) (C : X → Prop)
    (s r : X) (T U : X → X → Prop) : Prop :=
  ∀ W : X → (X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop,
    (∀ j, SameRow Q j o → W j (fun _ => False) o o (fun _ _ => False) (fun _ _ => False)) →
    (∀ j k H x a b F G c d R V, W j H a b F G → IntrinsicSum Q j e k →
      BULive Q e o A B x → ¬ H x → BSrLevel Q e o A B t m H x a b F G c d R V →
      (∀ y, BUSpan Q e o A B H x y → ¬ H y →
        ∃ n l I J, BSrLevel Q e o A B t m H y a b F G n l I J) →
      W k (BUSpan Q e o A B H x) c d R V) → W i C s r T U

/-- If the lower representative could recover the tested position,
    it would recover the upper representative too. -/
theorem bsr_drop (level : BSrLevel Q e o A B t m C x a b T U s r R V) :
    ∃ p, BUSpan Q e o A B C x p ∧ ¬ C p ∧ ¬ BUSpan Q e o A B C p x := by
  obtain ⟨_,_,_,_,I,_,_,_,_,_,_,order,_,_,_,_,_,_,_,inside,blocks,_,
    ⟨u,v,p,q,uv,pq,ne,up⟩,_⟩ := level
  have xu := (inside u v (blocks.1 u v uv).1).1
  exact ⟨p,bu_nested xu up,(blocks.1 p q pq).2.1,
    fun px => order u v p q uv pq ne ⟨up,bu_nested px xu⟩⟩

#print axioms BSrPoles
#print axioms BSrLevel
#print axioms BSrWalk
#print axioms bsr_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
