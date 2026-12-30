import BInWeights
import BInRead
import BInMixed
import BInSquare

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

/-- Isolate the statements about signed totals that hold with
    no rational choices. The earlier tests remain explicit in the
    transfer of smallness from one order to the other. -/
def BInLaw (Q : X → X → Prop) (e o n : X) (F : X → X → Prop) : Prop :=
  (∀ m a b c, BOTotal Q e o F m a → BOTotal Q e o (BInPass Q e o F) m b →
    BOTotal Q e o (BODiv Q e o F) m c → IntrinsicSum Q a b c) ∧
  (∀ i, rc_count Q e o i → ∃ G, BInStack Q e o F i G ∧ BOData Q e o G) ∧
  ∀ i G, BInStack Q e o F i G →
    BInWeights Q e o i G ∧
    (∀ t, rpow_at Q e o n i t → BInFirst Q e o G t ∧ BInFirst Q e o (BOTotal Q e o G) t) ∧
    (∃ H, BInStack Q e o (BODiv Q e o F) i H ∧
      ∀ m a b c, BOTotal Q e o G m a → BOTotal Q e o (BInPass Q e o G) m b →
        BOTotal Q e o H m c → IntrinsicSum Q a b c) ∧
    (∀ j, IntrinsicSum Q i e j → BInRead Q e o n i j F G) ∧
    ((∀ j, rc_count Q e o j → Smaller Q e o j i → BOFades Q e o F j) →
      (BOThin Q e o G ↔ BOFades Q e o F i))

theorem bin_law (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (data : BOData Q e o F) (unit : F e e) (fac : BBFactors Q e o F) :
    BInLaw Q e o n F := by
  refine ⟨fun _ _ _ _ => bin_add_total w data,?_,fun _ _ path =>
    ⟨bin_weights w data unit fac path,fun _ => bin_threshold w two prime data unit path,bin_delta w data path,
      fun _ => bin_read w two prime data unit fac path,bin_fade w data path⟩⟩
  intro i hi
  obtain ⟨G,path⟩ := bin_supply (F:=F) hi
  exact ⟨G,path,(bin_layer w data path).2⟩

/-- At any original divisor layer, compare its next two increments
    on the same prime or two distinct primes. -/
def BInPair (Q : X → X → Prop) (e o n : X) (G : X → X → Prop) : Prop :=
  ∀ p, CountPrime Q e o p →
    (∀ d g j k, am_mul Q e o p p d → G d g → BODiv Q e o G d j →
        BODiv Q e o (BODiv Q e o G) d k →
        ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y e x) ∧
    ∀ q t g j k, CountPrime Q e o q → ¬ SameRow Q p q → am_mul Q e o p q t →
      G t g → BODiv Q e o G t j → BODiv Q e o (BODiv Q e o G) t k →
      ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y n x

theorem bin_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) : BInPair Q e o n G :=
  fun _ hp => ⟨fun _ _ _ _ => bin_square w hA hB mask path hp,
    fun _ _ _ _ _ => bin_mixed w hA hB mask path two hp⟩

#print axioms BInLaw
#print axioms bin_law
#print axioms BInPair
#print axioms bin_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
