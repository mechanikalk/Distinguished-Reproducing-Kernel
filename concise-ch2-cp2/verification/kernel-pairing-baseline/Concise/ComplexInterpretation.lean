import Concise.PolynomialSemanticsCore
import Mathlib.Data.Complex.Basic

/-!
The existing complex semiring interpretation, isolated from signed kernels.
The public KernelFromCore.complexInterpretation name is retained. All laws are
proved by the existing complex field structure; no law is a new axiom or an
unproved interface parameter. These remain Mathlib/Lean foundations.
-/
noncomputable section
namespace Concise.KernelFromCore
open PolynomialSemanticsCore

/-- The actual complex operations supply every interpretation equation. -/
def complexInterpretation : Interpretation ℂ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  add_zero := _root_.add_zero
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  mul_one := _root_.mul_one
  mul_zero := MulZeroClass.mul_zero
  mul_add := _root_.mul_add

end Concise.KernelFromCore
