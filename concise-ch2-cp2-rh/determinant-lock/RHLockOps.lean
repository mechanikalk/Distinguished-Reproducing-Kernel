import Init.Prelude

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

/-- Scalar operations and the identities used in the rank calculation.
    The comparison may be equality of names or equality of entire rows. -/
structure Ops (K : Type) where
  same : K → K → Prop
  zero : K
  one : K
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  bar : K → K
  refl : ∀ a, same a a
  symm : ∀ {a b}, same a b → same b a
  trans : ∀ {a b c}, same a b → same b c → same a c
  ac : ∀ {a b c d}, same a c → same b d → same (add a b) (add c d)
  sc : ∀ {a b c d}, same a c → same b d → same (sub a b) (sub c d)
  mc : ∀ {a b c d}, same a c → same b d → same (mul a b) (mul c d)
  bc : ∀ {a b}, same a b → same (bar a) (bar b)
  mu : ∀ a, same (mul one a) a
  mz : ∀ a, same (mul zero a) zero
  az : ∀ a, same (add zero a) a
  za : ∀ a, same (add a zero) a
  sz : ∀ a, same (sub a zero) a
  ma : ∀ a b c, same (mul (mul a b) c) (mul a (mul b c))
  comm : ∀ a b, same (mul a b) (mul b a)
  dist : ∀ a b c, same (mul a (add b c)) (add (mul a b) (mul a c))
  diff : ∀ a b c, same (mul a (sub b c)) (sub (mul a b) (mul a c))
  invol : ∀ a, same (bar (bar a)) a
  bmul : ∀ a b, same (bar (mul a b)) (mul (bar a) (bar b))
  bone : same (bar one) one
  bzero : same (bar zero) zero

variable {K : Type} (R : Ops K)
local infix:50 " ≋ " => R.same
local infixl:65 " ⊕ₗ " => R.add
local infixl:65 " ⊖ₗ " => R.sub
local infixl:70 " ⊗ₗ " => R.mul

/-- The norm-one condition supplies a two-sided inverse. -/
def phase (a : K) := a ⊗ₗ R.bar a ≋ R.one

def square (a : K) := a ⊗ₗ a
def cube (a : K) := a ⊗ₗ square R a
def sixth (a : K) := square R (cube R a)
def root (a : K) := phase R a ∧ (sixth R a ≋ R.one)

#print axioms Ops
#print axioms phase
#print axioms square
#print axioms cube
#print axioms sixth
#print axioms root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
