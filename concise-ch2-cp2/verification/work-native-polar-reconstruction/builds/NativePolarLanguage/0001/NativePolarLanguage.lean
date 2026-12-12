import NativePolarTolerance
import NativePolarCodeBounds

/-! The internal statement quantifies over points, finite terms,
integer certificates and sequences. Neither a chart nor a scalar
field, a set of limits or a map assigning coordinates is a parameter. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Plus Times Conjugate)
open NativeDirectUpdate (Fixed)
variable {X : Type}

def CodedCauchy (c : Nat → GaussianCode) :=
  ∀ n : Nat, ∃ N, ∀ r s, N≤r → N≤s → GaussianCode.Near (c r) (c s) n

def Drawings (Q : X → X → Prop) (e f i : X) (u : Nat → X) :=
  ∃ c, CodedCauchy c ∧ ∀ n, Encoded Q e f i (c n) (u n)

def DrawsTo (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  Drawings Q e f i u ∧ Tends Q e f i u x

def Preserved (Q : X → X → Prop) (e f i : X) (T : X → X → X → Prop) :=
  ∀ {u v w x y z}, DrawsTo Q e f i u x → DrawsTo Q e f i v y → DrawsTo Q e f i w z →
    (∀ n, T (u n) (v n) (w n)) → T x y z

structure DrawingLimits (Q : X → X → Prop) (e f i : X) : Prop where
  complete : ∀ {u}, Drawings Q e f i u → ∃ x, Tends Q e f i u x
  unique : ∀ {u x y}, DrawsTo Q e f i u x → Tends Q e f i u y → x=y
  dense : ∀ x, Radial Q e x → ∃ u, DrawsTo Q e f i u x
  plus : Preserved Q e f i (Plus Q e f)
  times : Preserved Q e f i (Times Q e f)
  conjugate : ∀ {u v x y}, DrawsTo Q e f i u x → DrawsTo Q e f i v y →
    (∀ n, Conjugate Q e f (u n) (v n)) → Conjugate Q e f x y

def Calibrates (Q : X → X → Prop) (e f i : X) :=
  Pencils Q e f ∧ GeometricDrawings Q e f i ∧ DrawingLimits Q e f i

def Compatible (Q : X → X → Prop) :=
  (∃ b, Fixed b ∧ ReadsShape Q b) ∧ ∃ e f i, Calibrates Q e f i

/-- The first two observations are entire point functions. Both signs,
the oriented grid and its imaginary mark are bound variables. -/
def Recognizes (k j : X → X → X) :=
  let Q := Incidence k
  (∃ b, Fixed b ∧ ReadsShape Q b) ∧
    ∃ e f i a g sign face, Calibrates Q e f i ∧
      Turn Q e f e a ∧ Turn Q e f f g ∧
      (∀ x y, SignedVolume Q e f sign x y (k x y)) ∧
      (∀ x y, SignedVolume Q a g face x y (j x y))

#print axioms CodedCauchy
#print axioms DrawingLimits
#print axioms Calibrates
#print axioms Compatible
#print axioms Recognizes
end Concise.NativeIncidenceDiagram
