import NativeContinuityReturn
import NativeContinuityContact

/-! Stability asks for preservation of tested relations. Each comparison uses one simultaneous observation per mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

def Common (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x : X) :=
  Source Q e U ∧ Intersects Q e U x

def PreservesTwo (Q : X → X → Prop) (e : X) (R : X → X → Prop) :=
  ∀ {U V x y}, Common Q e U x → Common Q e V y →
    (∀ j, Mark Q e j → ∃ u v, U j u ∧ V j v ∧ R u v) → R x y

def PreservesThree (Q : X → X → Prop) (e : X) (R : X → X → X → Prop) :=
  ∀ {U V W x y z}, Common Q e U x → Common Q e V y → Common Q e W z →
    (∀ j, Mark Q e j → ∃ u v w, U j u ∧ V j v ∧ W j w ∧ R u v w) → R x y z

structure Stable (Q : X → X → Prop) (e : X) : Prop where
  incidence : PreservesTwo Q e Q
  star : PreservesTwo Q e (Projective.star Q e)
  inverse : PreservesTwo Q e (Projective.inverse Q e)
  plus : PreservesThree Q e (Projective.plus Q e)
  minus : PreservesThree Q e (Projective.minus Q e)
  times : PreservesThree Q e (Projective.times Q e)

theorem settled_separated (s : Settled Q e) (turn : Basis.Turning Q e f j) :
    Separated Q e f := by
  apply separated_of_one (on_turn m turn) turn
  intro W r t h k
  obtain ⟨src,hr⟩ := (run_intersection m turn).mpr h
  obtain ⟨_,_,one⟩ := settled_point m s src
  exact (one _ hr).trans (one _ ((run_intersection m turn).mpr k).2).symm

#print axioms settled_separated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
