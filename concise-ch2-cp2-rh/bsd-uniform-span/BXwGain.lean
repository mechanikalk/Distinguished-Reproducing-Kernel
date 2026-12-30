import BXwCopy
import BXwRead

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

/-- A gain relative to the earlier marks. Only actual hits may witness
    a new position. Such a position must lie below y in the original span. -/
def BXwGain (Q : X → X → Prop) (e o A B h d p r y b : X) (C : X → Prop)
    (F V : X → X → Prop) : Prop :=
  (∀ z t, F z t → BUPoint Q e o A B z t → V z t) ∧
  (∀ z t, V z t → BCeGate Q e o d r z t ∧
    (BUPoint Q e o A B z t →
      (∃ u v, F u v ∧ SameRow Q z u ∧ SameRow Q t v) ∨
      (BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y))) ∧
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BXwRead Q e o A B p i b V G

/-- The original mask, the actual maximum and the same centers I apply
    to every marking of the inner box, at every divisor depth. -/
def BXwGrid (Q : X → X → Prop) (e o A B h d k s p y : X) (C : X → Prop)
    (I : X → X → Prop) : Prop :=
  ¬ CountDvd Q e o p h ∧
  ∃ r l, BHwMax Q e o A B p r ∧ Within Q e o s r ∧ BHwLoss Q e o A B h d p l ∧
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BCeFit Q e o A B p i l (BCeGate Q e o d r) (BOTotal Q e o G)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ a F, (∀ x t, F x t → BCeGate Q e o d s x t ∧ (BUPoint Q e o A B x t → C x)) →
    BXwRead Q e o A B p i a F G →
    ∀ m u n, IntrinsicSum Q k e m → IntrinsicSum Q a e u → am_mul Q e o m u n →
      ∃ b V, IntrinsicSum Q b e n ∧ Within Q e o b l ∧ BXwGain Q e o A B h d p r y b C F V ∧
        ∃ U, BCuList Q e o A B a U ∧
          (∀ x t, F x t → BUPoint Q e o A B x t → U x t) ∧
          (∀ x t, U x t → ∃ z v, F z v ∧ SameRow Q x z ∧ SameRow Q t v) ∧
          BSrBlocks Q e o A B u C U I V ∧
          ∀ x t, I x t → ∃ v, IntrinsicSum Q v t o ∧
            ∀ z q, BCuSide Q e o A B x v U z q → V z q

/-- Read the enlarged blocks against the full loss at this prime.
    The maximal gate is measured independently of the blocks. -/
theorem bxw_gain (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (old : BUClosed Q e o A B C)
    (top : BHwMax Q e o A B p r) (hp : CountPrime Q e o p)
    (ph : ¬ CountDvd Q e o p h) (common : BCeTotal Q e o A B h d r l)
    (centers : ∀ x t, I x t → BUSpan Q e o A B C y x ∧ ¬ BUSpan Q e o A B C x y)
    (points : BCuList Q e o A B b V) (gate : ∀ x t, V x t → BCeGate Q e o d r x t)
    (blocks : BSrBlocks Q e o A B u C U I V)
    (keep : ∀ x t, U x t → V x t)
    (cover : ∀ x t, U x t → ∃ z v, F z v ∧ SameRow Q x z ∧ SameRow Q t v)
    (all : ∀ x t, F x t → BUPoint Q e o A B x t → U x t) :
    Within Q e o b l ∧ BXwGain Q e o A B h d p r y b C F V := by
  obtain ⟨hr,⟨ar,br,wide⟩,_⟩ := top
  have inner := fun x t hit => (gate x t hit).1
  have left := bce_full w hr ar br hp wide points inner
  have bound := bce_transfer w hr ar br hp wide hr hp wide inner
    (fun x t hit => ⟨inner x t hit,gate x t hit⟩) left (common.2 p hp ph wide).1
  refine ⟨bound,fun x t hit pt => keep x t (all x t hit pt),?_,
    fun _ _ path => bxw_read w hr ar br mask hp ph wide points inner path⟩
  intro z t hit
  refine ⟨gate z t hit,fun _ => ?_⟩
  rcases blocks.2 z t hit with prior|⟨x,v,xv,xz,zx⟩
  · exact .inl (cover z t prior)
  obtain ⟨yx,no⟩ := centers x v xv
  exact .inr ⟨bu_nested yx xz,fun cz => (blocks.1 x v xv).2.1
    (zx C old (fun _ yes => yes) cz),fun zy => no (bu_nested xz zy)⟩

#print axioms BXwGain
#print axioms BXwGrid
#print axioms bxw_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
