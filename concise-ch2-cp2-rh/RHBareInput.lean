import Foundations
import RHRepeatReading

/-!
The operation on the original points is ContactArea (ContactLevel Q).
Every intermediate point and motion is bound inside these formulas.
Origin means an empty row. IntrinsicSum uses the existing total
relations compatible with directional comparisons and the blank.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile (IntrinsicSum)
open Concise.NativeIncidencePlane (Origin)

variable {X : Type}

/-- Use a diagonal contact to recognize the presentation.
    In its absence read the opposite column. -/
def ContactLevel (Q : X → X → Prop) (x y : X) :=
  ((∃ i, Q i i) ∧ Q x y) ∨
  ((¬ ∃ i, Q i i) ∧ ∃ o n, Origin Q o ∧ IntrinsicSum Q y n o ∧ Q x n)

/-- The response to p is read by moving a single comparison.
    The same change sends u to x and p to v. Only the two contacts
    u with y and v with the test point are inspected. -/
def ContactProduct (Q : X → X → Prop) (x y p z : X) :=
  ∀ t, Q z t ↔ ∃ H G u v, Contact.Paired Q H G ∧
    H u x ∧ H p v ∧ Q u y ∧ Q v t

/-- Apply the two contact products and add each response once.
    This construction has no mark, frame or signed coordinate. -/
def ContactColumn (Q : X → X → Prop) (x y u v : X) :=
  ∃ a b c, ContactProduct Q u y x a ∧ IntrinsicSum Q u a b ∧
    ContactProduct Q x y b c ∧ IntrinsicSum Q b c v

/-- Apply the two crossed products to a point and compare their
    outputs by addition. All four points are arbitrary. -/
def ContactMinor (Q : X → X → Prop) (u v k l p z : X) :=
  ∃ r s t h, ContactProduct Q v l p r ∧ ContactProduct Q u k r s ∧
    ContactProduct Q v k p t ∧ ContactProduct Q u l t h ∧ IntrinsicSum Q h z s

/-- Only contact products, addition and a witnessed contact are
    needed to compare the incoming and outgoing oriented areas. -/
def ContactArea (Q : X → X → Prop) (x y p z : X) :=
  ∃ u v k l i j r s, ContactColumn Q x y u i ∧ ContactColumn Q x y v j ∧
    ContactMinor Q u v k l r s ∧ (∃ a, Q s a) ∧
    ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t

#print axioms ContactLevel
#print axioms ContactProduct
#print axioms ContactColumn
#print axioms ContactMinor
#print axioms ContactArea
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
