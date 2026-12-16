import NativeGenerationDual

/-! All size tests use the ordered cone of squared scalar norms.
A bound on x concerns its squared size. -/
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

def Bound (Q : X → X → Prop) (e f x a : X) :=
  ∃ n b, NormGraph Q e f x n ∧ Represented Q e f b ∧ Plus Q e f n b a

def Finite (Q : X → X → Prop) (e f x : X) :=
  ∃ t, Positive Q e t ∧ Bound Q e f x t

def Small (Q : X → X → Prop) (e f x : X) :=
  ∀ t, Positive Q e t → Bound Q e f x t

def Separated (Q : X → X → Prop) (e f : X) :=
  ∀ x, Small Q e f x → Origin Q x

def OneEnd (Q : X → X → Prop) (e i : X) :=
  ∀ U x y, Basis.Run Q e i U x → Basis.Run Q e i U y → x=y

def Finish (Q : X → X → Prop) (e i : X) :=
  ∀ {U}, Flow.Printed Q e i U → Flow.FastGraph Q e U → Basis.Live Q e U → ∃ x, Flow.End Q e U x

#print axioms Bound
#print axioms Finite
#print axioms Small
#print axioms Separated
#print axioms OneEnd
#print axioms Finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
