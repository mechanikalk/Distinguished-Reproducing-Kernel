import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The positive seventy-point Fourier transform

The powers of the primitive root are distinct. Their Vandermonde matrix
is nonsingular, so all seventy components together determine the input.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

def ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(70 : ℕ))

theorem primitive : IsPrimitiveRoot ζ 70 := Complex.isPrimitiveRoot_exp 70 (by decide)

/-- The unnormalized discrete Fourier transform with positive exponent. -/
def dft : Module.End ℂ (Fin 70 → ℂ) where
  toFun v k := ∑ j : Fin 70, v j * ζ ^ (j.val * k.val)
  map_add' v w := by
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext k
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dft_apply (v : Fin 70 → ℂ) (k : Fin 70) :
    dft v k = ∑ j : Fin 70, v j * ζ ^ (j.val * k.val) := rfl

theorem dft_injective : Function.Injective dft := by
  have hi : Function.Injective (fun j : Fin 70 => ζ ^ j.val) :=
    fun i j he => Fin.ext (primitive.pow_inj i.isLt j.isLt he)
  intro v w he
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
  intro k
  simp only [← pow_mul]
  change dft (v - w) k = 0
  rw [map_sub, he, sub_self]
  rfl

#print axioms primitive
#print axioms dft_apply
#print axioms dft_injective

end CompactDualSpectrum.Seventy
