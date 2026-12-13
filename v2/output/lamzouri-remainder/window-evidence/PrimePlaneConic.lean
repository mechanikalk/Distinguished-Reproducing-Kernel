import PrimePlanePhase
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# A conic model in the complex projective plane

The character supplies the parameter `z` of the conic `[1 : z : z²]`.
Each translation acts through an invertible diagonal matrix. Doubling is
represented by the homogeneous quadratic map squaring each coordinate.
The character is only given by the noncomputable existence theorem.
-/

noncomputable section
namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison

abbrev CP2 := Projectivization ℂ (Fin 3 → ℂ)

/-- The three coordinates are `1`, `z` and `z²`, in that order. -/
def conicVec (z : ℂ) (i : Fin 3) : ℂ := z ^ i.val

theorem conic_nonzero (z : ℂ) : conicVec z ≠ 0 := by
  intro he
  have h : z ^ 0 = 0 := congrFun he 0
  exact one_ne_zero ((pow_zero z).symm.trans h)

theorem conic_relation (z : ℂ) :
    conicVec z 0 * conicVec z 2 = (conicVec z 1) ^ 2 := by
  change z ^ 0 * z ^ 2 = (z ^ 1) ^ 2
  rw [pow_zero, one_mul, pow_one]

theorem conic_separates {z w t : ℂ} (he : t • conicVec w = conicVec z) :
    z = w := by
  have h₀ : t * w ^ 0 = z ^ 0 := congrFun he 0
  have h₁ : t * w ^ 1 = z ^ 1 := congrFun he 1
  rw [pow_zero, pow_zero, mul_one] at h₀
  rw [h₀, one_mul, pow_one, pow_one] at h₁
  exact h₁.symm

def conicPoint (z : ℂ) : CP2 := Projectivization.mk ℂ (conicVec z) (conic_nonzero z)

theorem conic_injective : Function.Injective conicPoint := by
  intro z w he
  obtain ⟨_, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  exact conic_separates ht

/-- The linear map with diagonal `(1, u, u²)`. -/
def conicDiag (u : ℂ) : Module.End ℂ (Fin 3 → ℂ) where
  toFun X i := u ^ i.val * X i
  map_add' X Y := funext fun i => mul_add (u ^ i.val) (X i) (Y i)
  map_smul' c X := funext fun i => mul_left_comm (u ^ i.val) c (X i)

theorem conicDiag_bijective {u : ℂ} (hu : u ≠ 0) : Function.Bijective (conicDiag u) := by
  constructor
  · intro X Y he
    exact funext fun i => mul_left_cancel₀ (pow_ne_zero i.val hu) (congrFun he i)
  · intro X
    refine ⟨conicDiag u⁻¹ X, ?_⟩
    funext i
    change u ^ i.val * ((u⁻¹) ^ i.val * X i) = X i
    rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hu)]

theorem conicDiag_apply (u z : ℂ) : conicDiag u (conicVec z) = conicVec (u * z) :=
  funext fun i => (mul_pow u z i.val).symm

theorem conic_translate {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    Projectivization.map (conicDiag u) (conicDiag_bijective hu).1
      (conicPoint z) = conicPoint (u * z) := by
  rw [conicPoint, conicPoint, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, conicDiag_apply]⟩

/-- The homogeneous quadratic map on representatives. -/
def coordSquare (X : Fin 3 → ℂ) (i : Fin 3) : ℂ := X i ^ 2

theorem coordSquare_nonzero {X : Fin 3 → ℂ} (hX : X ≠ 0) : coordSquare X ≠ 0 := by
  intro he
  apply hX
  funext i
  exact sq_eq_zero_iff.mp (congrFun he i)

def projectiveSquare (P : CP2) : CP2 :=
  Projectivization.mk ℂ (coordSquare P.rep) (coordSquare_nonzero P.rep_nonzero)

/-- Squaring any representative gives the same projective point. -/
theorem projectiveSquare_mk {X : Fin 3 → ℂ} (hX : X ≠ 0) :
    projectiveSquare (Projectivization.mk ℂ X hX) =
      Projectivization.mk ℂ (coordSquare X) (coordSquare_nonzero hX) := by
  rw [projectiveSquare, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ X hX
  refine ⟨(a : ℂ) ^ 2, ?_⟩
  rw [← ha]
  funext i
  exact (mul_pow (a : ℂ) (X i) 2).symm

theorem conic_square (z : ℂ) : coordSquare (conicVec z) = conicVec (z ^ 2) :=
  funext fun i => pow_right_comm z i.val 2

theorem conic_double (z : ℂ) : projectiveSquare (conicPoint z) = conicPoint (z ^ 2) := by
  rw [conicPoint, conicPoint, projectiveSquare_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, conic_square]⟩

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- One faithful unit character simultaneously realizes all translations
and doubling on the same embedded set of projective points. -/
theorem exists_conic_model :
    ∃ z : P256.E.Point → ℂ, Function.Injective z ∧ z 0 = 1 ∧
      (∀ P Q, z (P + Q) = z P * z Q) ∧ (∀ P, ‖z P‖ = 1) ∧
      Function.Injective (conicPoint ∘ z) ∧
      (∀ P, conicVec (z P) 0 * conicVec (z P) 2 = (conicVec (z P) 1) ^ 2) ∧
      (∀ P, ∃ h : Function.Bijective (conicDiag (z P)), ∀ Q,
        conicDiag (z P) (conicVec (z Q)) = conicVec (z (P + Q)) ∧
        Projectivization.map (conicDiag (z P)) h.1 (conicPoint (z Q)) =
          conicPoint (z (P + Q))) ∧
      (∀ P, coordSquare (conicVec (z P)) = conicVec (z ((2 : ℕ) • P)) ∧
        projectiveSquare (conicPoint (z P)) = conicPoint (z ((2 : ℕ) • P))) := by
  obtain ⟨z, hi, hz, ha, hn⟩ := exists_phase
  refine ⟨z, hi, hz, ha, hn, conic_injective.comp hi, fun P => conic_relation (z P), ?_, ?_⟩
  · intro P
    have hp : z P ≠ 0 := fun he => zero_ne_one ((norm_zero : ‖(0 : ℂ)‖ = 0).symm.trans
      (by rw [← he, hn]))
    refine ⟨conicDiag_bijective hp, ?_⟩
    intro Q
    rw [ha]
    exact ⟨conicDiag_apply _ _, conic_translate hp _⟩
  · intro P
    rw [two_nsmul, ha, ← sq]
    exact ⟨conic_square _, conic_double _⟩

#print axioms conic_injective
#print axioms conic_translate
#print axioms conic_double
#print axioms exists_conic_model

end CompactDualSpectrum.Plane
