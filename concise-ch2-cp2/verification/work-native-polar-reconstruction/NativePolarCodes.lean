import NativePolarDenominators

/-! Integer certificates for Gaussian expressions. The two numerators
share a positive denominator. Distinct certificates may encode the same
number. Every arithmetic test compares integers after clearing factors. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram

structure GaussianCode where
  re : Int
  im : Int
  den : Nat

namespace GaussianCode

def D (c : GaussianCode) : Int := (c.den : Int)+1

def Test (c : GaussianCode) (r s n : Int) :=
  c.re*n=r*c.D ∧ c.im*n=s*c.D

def Same (c d : GaussianCode) := c.Test d.re d.im d.D
def Zero (c : GaussianCode) := c.Test 0 0 1
def One (c : GaussianCode) := c.Test 1 0 1
def Imag (c : GaussianCode) := c.Test 0 1 1
def Neg (c z : GaussianCode) := z.Test (-c.re) (-c.im) c.D

def Add (c d z : GaussianCode) :=
  z.Test (c.re*d.D+d.re*c.D) (c.im*d.D+d.im*c.D) (c.D*d.D)

def Mul (c d z : GaussianCode) :=
  z.Test (c.re*d.re-c.im*d.im) (c.re*d.im+c.im*d.re) (c.D*d.D)

def Inv (c z : GaussianCode) := ¬ c.Zero ∧ c.Mul z ⟨1,0,0⟩

def Eval : GaussianTerm → GaussianCode → Prop
  | .zero, z => z.Zero
  | .one, z => z.One
  | .imag, z => z.Imag
  | .neg u, z => ∃ x, Eval u x ∧ x.Neg z
  | .add u v, z => ∃ x y, Eval u x ∧ Eval v y ∧ x.Add y z
  | .mul u v, z => ∃ x y, Eval u x ∧ Eval v y ∧ x.Mul y z
  | .inv u, z => ∃ x, Eval u x ∧ x.Inv z

def value (c : GaussianCode) : NativeGaussianRational.Scalar :=
  ⟨(c.re : Rat)/((c.den : Rat)+1),(c.im : Rat)/((c.den : Rat)+1)⟩

theorem cast_D (c : GaussianCode) : (c.D : Rat)=(c.den : Rat)+1 := by
  rw [D,Rat.intCast_add]
  rfl

theorem pos_D (c : GaussianCode) : (0 : Rat)<(c.D : Rat) := by
  rw [cast_D]
  have h : (0 : Rat)≤(c.den : Rat) := Rat.natCast_nonneg
  grind

#print axioms Same
#print axioms Zero
#print axioms One
#print axioms Imag
#print axioms Neg
#print axioms Add
#print axioms Mul
#print axioms Inv
#print axioms Eval
end GaussianCode
end Concise.NativeIncidenceDiagram
