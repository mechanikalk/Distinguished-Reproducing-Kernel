import NativeJointConstructedDualForms
import NativeJointGenericSentence

/-! Exact connection to the existing native kernel expressions. The native
overlap is linear in its first argument; the constructed Hermitian form is
conjugate-linear there, so the homogeneous arguments are exchanged explicitly.
Only the two bases and their cubic products are constructed. The hyperbolic
formula still takes a total inverse function as an explicit parameter; no
inverse law, nonzero denominator or scalar-field reconstruction is claimed.
-/
namespace Concise.NativeJointConstructedKernelBases
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient NativeJointOperatorReflectionQuotient
open NativeJointConstructedGeometry NativeJointConstructedDualForms
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)

def overlap (x y : Coord G J) : Scalar G J :=
  add G J (mul G J x.1 (star G J K y.1)) (mul G J x.2 (star G J K y.2))

theorem overlap_eq_pairing (x y : Coord G J) : overlap G J K x y = pairing G J K y x := by
  simp only [overlap, pairing, mul_comm]

def base (compact : Bool) (x y : Coord G J) : Scalar G J :=
  form G J K compact (affine G J y) (affine G J x)

theorem compact_base (x y : Coord G J) :
    base G J K true x y = add G J (one G J) (overlap G J K x y) := by
  unfold base
  rw [compact_affine, overlap_eq_pairing]

theorem hyperbolic_base (x y : Coord G J) :
    base G J K false x y = add G J (one G J) (neg G J (overlap G J K x y)) := by
  unfold base
  rw [hyperbolic_affine, overlap_eq_pairing]

def cube (a : Scalar G J) : Scalar G J := mul G J (mul G J a a) a

def operations (inverse : Scalar G J → Scalar G J) : NativeJointTypedMeaning.ScalarOps (Scalar G J) where
  zero := zero G J
  one := one G J
  neg := neg G J
  add := add G J
  mul := mul G J
  inv := inverse
  star := star G J K

theorem native_compact_kernel (inverse : Scalar G J → Scalar G J) (x y : Coord G J) :
    NativeJointGenericSentence.kernel (Index := Unit) (operations G J K inverse) true x y =
      cube G J (base G J K true x y) := by
  rw [compact_base]
  rfl

theorem native_hyperbolic_kernel (inverse : Scalar G J → Scalar G J) (x y : Coord G J) :
    NativeJointGenericSentence.kernel (Index := Unit) (operations G J K inverse) false x y =
      inverse (cube G J (base G J K false x y)) := by
  rw [hyperbolic_base]
  rfl

end Concise.NativeJointConstructedKernelBases
