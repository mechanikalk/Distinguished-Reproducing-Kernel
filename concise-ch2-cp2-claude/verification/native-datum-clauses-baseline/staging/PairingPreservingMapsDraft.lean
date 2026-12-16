import BisectorReadouts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Derive linearity and invertibility from preservation of the actual pairing.
No linearity premise is imposed on the initial function. The fixed scalar
field and the three-dimensional module remain part of this model. -/
noncomputable section
namespace Concise.BisectorReadoutsDraft
open HermitianCycles BisectorDescent Matrix

def sign (compact : Bool) : ℂ := if compact then 1 else -1

def recovery (compact : Bool) (g : Homogeneous → Homogeneous) (z : Homogeneous) : Homogeneous :=
  ![signedHermitian compact z (g ![1, 0, 0]),
    sign compact * signedHermitian compact z (g ![0, 1, 0]),
    sign compact * signedHermitian compact z (g ![0, 0, 1])]

theorem pairing_add_left (compact : Bool) (x y p : Homogeneous) :
    signedHermitian compact (x + y) p =
      signedHermitian compact x p + signedHermitian compact y p := by
  cases compact <;> simp [signedHermitian, add_mul] <;> ring

def recoveryLinear (compact : Bool) (g : Homogeneous → Homogeneous) : Homogeneous →ₗ[ℂ] Homogeneous where
  toFun := recovery compact g
  map_add' x y := by
    ext i
    fin_cases i <;> simp [recovery, pairing_add_left, mul_add]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [recovery, QuadranceSpread.pairing_smul_left, mul_left_comm]

theorem recovery_leftInverse (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (x : Homogeneous) : recoveryLinear compact g (g x) = x := by
  change recovery compact g (g x) = x
  unfold recovery
  simp only [hg]
  ext i
  fin_cases i <;> cases compact <;> simp [signedHermitian, sign]

theorem recovery_injective (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y) :
    Function.Injective (recoveryLinear compact g) :=
  LinearMap.injective_iff_surjective.mpr (fun x => ⟨g x, recovery_leftInverse compact g hg x⟩)

def preservingLinear (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y) :
    Homogeneous →ₗ[ℂ] Homogeneous where
  toFun := g
  map_add' x y := by
    apply recovery_injective compact g hg
    simp only [map_add, recovery_leftInverse compact g hg]
  map_smul' a x := by
    apply recovery_injective compact g hg
    simp only [map_smul, recovery_leftInverse compact g hg, RingHom.id_apply]

theorem preserving_bijective (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y) :
    Function.Bijective g := by
  have hi : Function.Injective g := fun x y h => by
    have he := congrArg (recoveryLinear compact g) h
    simpa only [recovery_leftInverse compact g hg] using he
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := preservingLinear compact g hg)).mp hi⟩

def preservingEquiv (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y) :
    Homogeneous ≃ₗ[ℂ] Homogeneous :=
  LinearEquiv.ofBijective (preservingLinear compact g hg) (preserving_bijective compact g hg)

theorem preservingEquiv_apply (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (x : Homogeneous) : preservingEquiv compact g hg x = g x := rfl

theorem bisector_pairing_preserving_image (compact : Bool) (g : Homogeneous → Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (A B : Ray) :
    rayMap (preservingEquiv compact g hg) '' bisector compact A B =
      bisector compact (rayMap (preservingEquiv compact g hg) A)
        (rayMap (preservingEquiv compact g hg) B) :=
  bisector_unitary_image compact (preservingEquiv compact g hg) hg A B

end Concise.BisectorReadoutsDraft
