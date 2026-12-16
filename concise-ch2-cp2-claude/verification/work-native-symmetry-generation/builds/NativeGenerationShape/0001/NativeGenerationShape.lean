import NativeDirectionDual

/-! A label rule on the first line can be tested by comparing the
response to rescaling and the central second difference. These
definitions contain no powers, degree, or externally named number. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

variable {F G D : X → X → Prop} {h n : X}
open Projective (plus times)

def Bend (Q : X → X → Prop) (e : X) (F : X → X → Prop) (x y t : X) :=
  ∃ u v a b c d w, plus Q e x y u ∧ plus Q e v y x ∧
    F u a ∧ F v b ∧ F x c ∧ plus Q e a b w ∧ plus Q e c c d ∧ plus Q e d t w

structure Curve (Q : X → X → Prop) (e : X) (F : X → X → Prop) : Prop where
  total : ∀ x, Radial Q e x → ∃ a, F x a
  axis : ∀ {x a}, F x a → Radial Q e x ∧ Radial Q e a
  unit : F e e
  scales : ∀ D, Dilation Q D → ∃ G, Dilation Q G ∧
    ∀ {x y a b}, D x y → F x a → F y b → G a b
  linear : ∀ y, Radial Q e y → ∃ D, Dilation Q D ∧ ∀ {x t}, Bend Q e F x y t → D x t
  curved : ∃ n, Bend Q e F e e n ∧ ¬ Origin Q n

#print axioms Bend
#print axioms Curve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
