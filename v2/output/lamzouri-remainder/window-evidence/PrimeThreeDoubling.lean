import PrimeThreeBounds
import PrimeThreeFourier
import PrimeThreeRational
import PrimeDirectEight
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# No affine doubling law in the three Fourier coordinates

The identity has vector zero, forcing the affine offset to vanish. Undoing
the Fourier transformation gives a complex linear map on rational triples.
Applying a rational linear functional fixing 1 to the outputs preserves
all the required equalities. The resulting rational map would have an
eight-cycle in dimension three, contradicting the cyclotomic obstruction.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private def readings (P : P256.E.Point) : Fin 3 → ℚ :=
  let c := coordinates (Direct.raw P)
  ![c.1, c.2.1, c.2.2]

private theorem readings_cast (P : P256.E.Point) :
    (Algebra.linearMap ℚ ℂ).compLeft (Fin 3) (readings P) = vector P := by
  funext i
  fin_cases i <;> rfl

private theorem readings_injective : Function.Injective readings := by
  intro P Q h
  apply vector_injective
  rw [← readings_cast, ← readings_cast, h]

/-- Any exact complex action on the Fourier triples induces a rational action
on the original readings, with no invertibility condition on the action. -/
private theorem rational_action (f : P256.E.Point → P256.E.Point)
    (T : Module.End ℂ (Fin 3 → ℂ))
    (h : ∀ P, T (complexVector P) = complexVector (f P)) :
    ∃ R : Module.End ℚ (Fin 3 → ℚ), ∀ P, R (readings P) = readings (f P) := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)
  let g := (Algebra.linearMap ℚ ℂ).compLeft (Fin 3)
  let q := p.compLeft (Fin 3)
  have qg (Y : Fin 3 → ℚ) : q (g Y) = Y := by
    funext i
    change p (algebraMap ℚ ℂ (Y i)) = Y i
    rw [← mul_one (algebraMap ℚ ℂ (Y i)), ← Algebra.smul_def, map_smul, hp, smul_eq_mul, mul_one]
  let e := LinearEquiv.ofInjectiveEndo fourier fourier_injective
  let S := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  refine ⟨q.comp ((S.restrictScalars ℚ).comp g), ?_⟩
  intro P
  change q (e.symm (T (e (g (readings P))))) = _
  rw [show g (readings P) = vector P from readings_cast P]
  change q (e.symm (T (complexVector P))) = _
  rw [h P]
  change q (e.symm (e (vector (f P)))) = _
  rw [e.symm_apply_apply, ← readings_cast]
  exact qg _

private theorem return_four {A : Type*} (R : Module.End ℚ (Fin 3 → ℚ))
    (v : A → Fin 3 → ℚ) (hv : Function.Injective v) (f : A → A)
    (h : ∀ P, R (v P) = v (f P)) (P : A) (h8 : f^[8] P = P) : f^[4] P = P := by
  have hi := exact_iterate v f R h
  have h4 := rational_eight (by simp) R (v P) ((hi 8 P).trans (congrArg v h8))
  exact hv ((hi 4 P).symm.trans h4)

/-- No fixed complex affine map doubles all points in this encoding. -/
theorem no_affine_doubling (T : Module.End ℂ (Fin 3 → ℂ)) (b : Fin 3 → ℂ) :
    ¬ ∀ P : P256.E.Point, T (complexVector P) + b = complexVector ((2 : ℕ) • P) := by
  intro step
  have hb := step 0
  rw [nsmul_zero, complex_zero, map_zero, zero_add] at hb
  have h (P : P256.E.Point) : T (complexVector P) = complexVector ((2 : ℕ) • P) := by
    simpa only [hb, add_zero] using step P
  obtain ⟨R, hR⟩ := rational_action (fun P => (2 : ℕ) • P) T h
  have obstruction (f : P256.E.Point → P256.E.Point) (n : ℕ)
      (hr : ∀ P, R (readings P) = readings (f P))
      (h8 : (f^[n])^[8] basePoint = basePoint)
      (h4 : (f^[n])^[4] basePoint ≠ basePoint) : False :=
    h4 (return_four (R ^ n) readings readings_injective (f^[n])
      (exact_iterate readings f R hr n) basePoint h8)
  exact obstruction (fun P => (2 : ℕ) • P) Direct.jump hR Direct.eight_return Direct.four_not_return

#print axioms no_affine_doubling

end CompactDualSpectrum.Three

