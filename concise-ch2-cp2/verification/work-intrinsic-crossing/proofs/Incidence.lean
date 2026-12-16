/-!
# From incidence to both comparisons

This file has no project imports. It contains the formulas whose bodies
are compared with the declarations in Crossing.proof by Check.lean.
Start with a binary relation Q on an arbitrary type X. The marks e and f
orient the grid. Only expression evaluation uses a further mark i.
-/
set_option genInjectivity false
set_option autoImplicit false

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)

def Corner (P : X → X → Prop) (e f d : X) : Prop :=
  Same P e e d ∧ Same P f f d

def Grid (P : X → X → Prop) (e f a b z : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ Same P e a z ∧
    ∃ d w, Corner P e f d ∧ Radial P d w ∧ Same P e b w ∧ Same P f z w

end Concise.NativeIncidencePlane

namespace Concise.NativeIncidenceDiagram.LocalBook

def SameRow {X : Type} (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

inductive Profile.Seed.Expr where
  | zero
  | unit
  | imag
  | shift (a b : Profile.Seed.Expr)

end Concise.NativeIncidenceDiagram.LocalBook

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type}

/- A common neighbour, with an origin fallback and a radial rule for equal rows. -/
def CrossAt (Q : X → X → Prop) (x y w : X) :=
  (∀ z, Q x z → Q y z → Q x w ∧ Q y w) ∧
    ((∀ z, Q x z → ¬ Q y z) → Origin Q w) ∧
    (SameRow Q x y → Radial Q x w)

def Crossing (Q : X → X → Prop) (B : X → X → X) :=
  ∀ x y, CrossAt Q x y (B x y)

/- The same eleven crossings as a term and as an existential diagram. -/
def chordWord (B : X → X → X) (g k x y : X) : X :=
  B (B (B (B x g) g) (B (B y k) k)) (B (B (B y g) g) (B (B x k) k))

def Chord (Q : X → X → Prop) (g k x y z : X) :=
  ∃ a b c d a' b' c' d' s t,
    CrossAt Q x g a' ∧ CrossAt Q a' g a ∧
    CrossAt Q y k b' ∧ CrossAt Q b' k b ∧
    CrossAt Q y g c' ∧ CrossAt Q c' g c ∧
    CrossAt Q x k d' ∧ CrossAt Q d' k d ∧
    CrossAt Q a b s ∧ CrossAt Q c d t ∧ CrossAt Q s t z

/- The reflected second mark supplies the other vertical probe. -/
def CrossAdd (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧
  ((Origin Q x ∧ z=y) ∨ (Origin Q y ∧ z=x) ∨
    (¬ Origin Q x ∧ ¬ Origin Q y ∧ ∃ g, CrossAt Q f f g ∧ Chord Q g f x y z))

/- The diagonal polar is the negative reciprocal of the conjugate. -/
def CrossSquare (Q : X → X → Prop) (e f x z : X) :=
  ((Origin Q x ∨ x=e) ∧ z=x) ∨
    ∃ y u v w t, CrossAdd Q e f x y e ∧ ¬ Origin Q x ∧ ¬ Origin Q y ∧
      CrossAt Q x x u ∧ CrossAt Q y y v ∧ CrossAdd Q e f u v w ∧
      CrossAt Q w w t ∧ CrossAdd Q e f z t x

/- Polarization determines the double of the product. -/
def CrossMul (Q : X → X → Prop) (e f x y z : X) :=
  ∃ a u v b w t, CrossAdd Q e f x y a ∧ CrossSquare Q e f x u ∧ CrossSquare Q e f y v ∧
    CrossSquare Q e f a b ∧ CrossAdd Q e f u v w ∧ CrossAdd Q e f z z t ∧ CrossAdd Q e f w t b

/- Subtraction, finite powers and the two idempotents. -/
def CrossDifference (Q : X → X → Prop) (e f x y z : X) :=
  CrossAdd Q e f y z x

def CrossPower (Q : X → X → Prop) (e f x : X) (n : Nat) (z : X) :=
  Nat.rec (motive := fun _ => X → Prop) (fun a => Radial Q e x ∧ a=e)
    (fun _ prev b => ∃ a, prev a ∧ CrossMul Q e f a x b) n z

def CrossBit (Q : X → X → Prop) (e f x : X) :=
  CrossSquare Q e f x x

def CrossBoth (Q : X → X → Prop) (e f x y z : X) :=
  CrossBit Q e f x ∧ CrossBit Q e f y ∧ CrossMul Q e f x y z

def CrossEitherBit (Q : X → X → Prop) (e f x y z : X) :=
  CrossBit Q e f x ∧ CrossBit Q e f y ∧
    ∃ a b, CrossAdd Q e f x y a ∧ CrossMul Q e f x y b ∧ CrossDifference Q e f a b z

/- Conjugation, pairing and the signed form. -/
def CrossStar (Q : X → X → Prop) (e f x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, CrossMul Q e f w y c ∧ ∃ o, Origin Q o ∧ CrossAdd Q e f e c o)

def CrossPair (Q : X → X → Prop) (e f x y z : X) :=
  ∃ a b c d u v r t, Grid Q e f a b x ∧ Grid Q e f c d y ∧
    CrossStar Q e f c u ∧ CrossStar Q e f d v ∧
    CrossMul Q e f a u r ∧ CrossMul Q e f b v t ∧ CrossAdd Q e f r t z

def CrossForm (Q : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) :=
  ∃ b, CrossPair Q e f x y b ∧
    (if sign then CrossAdd Q e f e b z else CrossAdd Q e f b z e)

/- The two sign conventions include the value at a pole. -/
def CrossCube (Q : X → X → Prop) (e f a z : X) :=
  ∃ b, CrossMul Q e f a a b ∧ CrossMul Q e f b a z

def CrossDual (Q : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) :=
  ∃ a, CrossForm Q e f sign x y a ∧
    if sign then CrossCube Q e f a z else ∃ d, CrossCube Q e f a d ∧
      ((Origin Q d ∧ Origin Q z) ∨ CrossMul Q e f d z e)

/- The measurement domain excludes poles before solving for the readings. -/
def CrossDenominator (Q : X → X → Prop) (e f : X) (sign : Bool) (x y d : X) :=
  ∃ a, CrossForm Q e f sign x x a ∧
    ∃ b, CrossForm Q e f sign y y b ∧ CrossMul Q e f a b d

def CrossDomain (Q : X → X → Prop) (e f : X) (sign : Bool) (x y : X) :=
  ∃ d, CrossDenominator Q e f sign x y d ∧ ¬ Origin Q d

def CrossMetric (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q t : X) :=
  ∃ d, CrossDenominator Q e f sign x y d ∧ ¬ Origin Q d ∧
    ∃ a b c, CrossForm Q e f sign x y a ∧ CrossForm Q e f sign y x b ∧
      CrossMul Q e f a b c ∧ CrossMul Q e f t d c ∧ CrossAdd Q e f t q e

def CrossQuadrance (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q : X) :=
  ∃ t, CrossMetric Q e f sign x y q t

def CrossSpread (Q : X → X → Prop) (e f : X) (sign : Bool) (x y t : X) :=
  ∃ q, CrossMetric Q e f sign x y q t

/- Finite expressions use three marked constants and a shift. -/
def CrossStep (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e y ∧ ∃ t, CrossAt Q y y t ∧ CrossAdd Q e f x t z

def CrossValue (Q : X → X → Prop) (e f i : X) (t : Seed.Expr) (x : X) : Prop :=
  Seed.Expr.rec (motive:=fun _ => X → Prop) (Origin Q) (fun v => v=e) (fun v => v=i)
    (fun _ _ A B z => ∃ a b, A a ∧ B b ∧ CrossStep Q e f a b z) t x

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
