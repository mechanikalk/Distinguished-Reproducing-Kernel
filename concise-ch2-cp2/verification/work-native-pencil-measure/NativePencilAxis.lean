import NativePencilSource

/-! Arithmetic drawings on the unit ray without a transverse mark. Each recursive step is a pair of point motions. -/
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

def DrawAdd (Q : X → X → Prop) (e o x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ PointShift Q o x y z

def DrawSubtract (Q : X → X → Prop) (e o x y z : X) := DrawAdd Q e o y z x

def DrawMultiply (Q : X → X → Prop) (e o x y z : X) :=
  Radial Q e y ∧ PointScale Q e o x y z

def DrawIterate (Q : X → X → Prop) (e o x y z : X) :=
  Radial Q e x ∧ ∀ R : X → X → Prop, R o e →
    (∀ j k a b, R j a → DrawAdd Q e o j e k → DrawMultiply Q e o a x b → R k b) → R y z

def DrawBit (Q : X → X → Prop) (e o x : X) := DrawMultiply Q e o x x x

def DrawBoth (Q : X → X → Prop) (e o x y z : X) :=
  DrawBit Q e o x ∧ DrawBit Q e o y ∧ DrawMultiply Q e o x y z

def DrawEither (Q : X → X → Prop) (e o x y z : X) :=
  DrawBit Q e o x ∧ DrawBit Q e o y ∧
    ∃ a b, DrawAdd Q e o x y a ∧ DrawMultiply Q e o x y b ∧ DrawSubtract Q e o a b z

variable (p : Spine Q e f o)
include p

theorem drawn_add (x y z : X) : DrawAdd Q e o x y z ↔ Projective.plus Q e x y z :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (point_shift p x y z)))

theorem drawn_subtract (x y z : X) : DrawSubtract Q e o x y z ↔ Projective.minus Q e x y z :=
  drawn_add p y z x

theorem drawn_multiply (x y z : X) : DrawMultiply Q e o x y z ↔ Projective.times Q e x y z :=
  (and_congr (p.low y) Iff.rfl).trans (centre_mul p x y z)

theorem drawn_iterate (x y z : X) : DrawIterate Q e o x y z ↔ Projective.exponent Q e x y z :=
  ⟨fun h => ⟨h.1,fun R init step => h.2 R (init o p.origin) fun j k a b v r t =>
    step j k a b v ((drawn_add p j e k).mp r) ((drawn_multiply p a x b).mp t)⟩,
   fun h => ⟨h.1,fun R init step => h.2 R (fun _ k => (p.pin k).symm ▸ init)
     fun j k a b v r t => step j k a b v ((drawn_add p j e k).mpr r) ((drawn_multiply p a x b).mpr t)⟩⟩

theorem drawn_bit (x : X) : DrawBit Q e o x ↔ Projective.bit Q e x :=
  drawn_multiply p x x x

theorem drawn_both (x y z : X) : DrawBoth Q e o x y z ↔ Projective.both Q e x y z :=
  and_congr (drawn_bit p x) (and_congr (drawn_bit p y) (drawn_multiply p x y z))

theorem drawn_either (x y z : X) : DrawEither Q e o x y z ↔ Projective.either Q e x y z :=
  and_congr (drawn_bit p x) (and_congr (drawn_bit p y) (exists_congr fun a =>
    exists_congr fun b => and_congr (drawn_add p x y a)
      (and_congr (drawn_multiply p x y b) (drawn_subtract p a b z))))

#print axioms DrawAdd
#print axioms DrawSubtract
#print axioms DrawMultiply
#print axioms DrawIterate
#print axioms DrawBit
#print axioms DrawBoth
#print axioms DrawEither
#print axioms drawn_add
#print axioms drawn_subtract
#print axioms drawn_multiply
#print axioms drawn_iterate
#print axioms drawn_bit
#print axioms drawn_both
#print axioms drawn_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
