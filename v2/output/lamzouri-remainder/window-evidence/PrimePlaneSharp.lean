import PrimePlanePhase
import PrimePlanePeriod

/-!
# A simultaneous complex linear model in the doubling period dimension

Index coordinates by the powers of two in their cyclic order modulo the
point count. Translation acts diagonally and doubling shifts coordinates.
The first two coordinates already separate the projective points.
The phase character is used only through its existence theorem.
-/

noncomputable section
namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

private def shiftEquiv {m : ℕ} [NeZero m] (s : Fin m) :
    (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) where
  toFun X i := X (i + s)
  invFun X i := X (i - s)
  left_inv X := funext fun i => congrArg X (sub_add_cancel i s)
  right_inv X := funext fun i => congrArg X (add_sub_cancel_right i s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagEquiv {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, u i ≠ 0) :
    (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) where
  toFun X i := u i * X i
  invFun X i := (u i)⁻¹ * X i
  left_inv X := funext fun i => inv_mul_cancel_left₀ (hu i) (X i)
  right_inv X := funext fun i => mul_inv_cancel_left₀ (hu i) (X i)
  map_add' X Y := funext fun i => mul_add (u i) (X i) (Y i)
  map_smul' c X := funext fun i => mul_left_comm (u i) c (X i)

variable {A : Type*} [AddCommGroup A]

private theorem phase_return (χ : AddChar A ℂ) {m n : ℕ}
    (hn : Nat.card A = n) (hper : (2 : ZMod n) ^ m = 1) (P : A) :
    χ P ^ (2 ^ m : ℕ) = χ P := by
  have hmod : (2 : ℕ) ^ m ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact hper
  have hd := addOrderOf_dvd_natCard P
  rw [hn] at hd
  have he : (2 ^ m : ℕ) • P = (1 : ℕ) • P :=
    nsmul_eq_nsmul_iff_modEq.mpr (hmod.of_dvd hd)
  rw [← χ.map_nsmul_eq_pow, he, one_smul]

private theorem simultaneous_lift (G : A) (χ : AddChar A ℂ)
    (hi : Function.Injective χ) (hnz : ∀ P, χ P ≠ 0) {m n : ℕ} (hm : 1 < m)
    (hn : Nat.card A = n) (hper : (2 : ZMod n) ^ m = 1) :
    ∃ (v : A → Fin m → ℂ) (T B : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)),
      (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      (∀ P, T (v P) = v (P + G)) ∧
      (∀ P, B (v P) = v ((2 : ℕ) • P)) := by
  letI : NeZero m := ⟨by omega⟩
  let s : Fin m := ⟨1, hm⟩
  let v : A → Fin m → ℂ := fun P i => χ P ^ (2 ^ i.val : ℕ)
  have hnz' (P : A) (i : Fin m) : v P i ≠ 0 := pow_ne_zero _ (hnz P)
  refine ⟨v, diagEquiv (v G) (hnz' G), shiftEquiv s, ?_, ?_, ?_, ?_⟩
  · intro P h
    exact hnz' P s (congrFun h s)
  · intro P Q a _ he
    have h₀ : χ P = a * χ Q := by
      simpa [v] using congrFun he (⟨0, by omega⟩ : Fin m)
    have h₁ : χ P ^ 2 = a * χ Q ^ 2 := by
      simpa [v, s] using congrFun he s
    apply hi
    apply mul_left_cancel₀ (hnz P)
    rw [← sq, h₁, sq, ← mul_assoc, ← h₀]
  · intro P
    funext i
    change χ G ^ (2 ^ i.val : ℕ) * χ P ^ (2 ^ i.val : ℕ) = χ (P + G) ^ (2 ^ i.val : ℕ)
    rw [χ.map_add_eq_mul, mul_pow, mul_comm]
  · intro P
    funext i
    change χ P ^ (2 ^ (i + s).val : ℕ) = χ ((2 : ℕ) • P) ^ (2 ^ i.val : ℕ)
    rw [χ.map_nsmul_eq_pow, ← pow_mul, ← pow_succ', Fin.val_add]
    change χ P ^ (2 ^ ((i.val + 1) % m) : ℕ) = χ P ^ (2 ^ (i.val + 1) : ℕ)
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i.val + 1 = m by omega, Nat.mod_self, pow_zero, pow_one,
        phase_return χ hn hper]

/-- The seven-point example closes after three coordinates since 2³ = 1 mod 7. -/
theorem seven_model :
    ∃ (v : ZMod 7 → Fin 3 → ℂ) (T B : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)),
      (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      (∀ P, T (v P) = v (P + 1)) ∧
      (∀ P, B (v P) = v ((2 : ℕ) • P)) := by
  have hcard : Nat.card (ZMod 7) = 7 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hne (P : ZMod 7) : ZMod.stdAddChar P ≠ 0 := by
    have h : ‖ZMod.stdAddChar P‖ = 1 := Circle.norm_coe (ZMod.toCircle P)
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  exact simultaneous_lift 1 ZMod.stdAddChar ZMod.injective_stdAddChar hne
    (by decide) hcard (by decide)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Both actions have invertible lifts with exact equality on representatives. -/
theorem sharp_model_equiv :
    let m := (nR - 1) / 2
    ∃ (v : P256.E.Point → Fin m → ℂ) (T B : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)),
      (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      (∀ P, T (v P) = v (P + basePoint)) ∧
      (∀ P, B (v P) = v ((2 : ℕ) • P)) := by
  obtain ⟨z, hi, hz, ha, hn⟩ := exists_phase
  have hnz (P : P256.E.Point) : z P ≠ 0 := by
    intro he
    have h := hn P
    rw [he, norm_zero] at h
    exact zero_ne_one h
  have hper : (2 : ZMod nR) ^ ((nR - 1) / 2) = 1 := by
    rw [← double_period, pow_orderOf_eq_one]
  exact simultaneous_lift basePoint ⟨z, hz, ha⟩ hi hnz (by decide +kernel) card_points hper

/-- The simultaneous projective model with the endomorphism interface. -/
theorem sharp_model :
    let m := (nR - 1) / 2
    ∃ (v : P256.E.Point → Fin m → ℂ) (T B : Module.End ℂ (Fin m → ℂ)),
      (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      (∀ P, ∃ t : ℂ, t ≠ 0 ∧ T (v P) = t • v (P + basePoint)) ∧
      (∀ P, ∃ t : ℂ, t ≠ 0 ∧ B (v P) = t • v ((2 : ℕ) • P)) := by
  obtain ⟨v, T, B, hv, hs, hT, hB⟩ := sharp_model_equiv
  refine ⟨v, T.toLinearMap, B.toLinearMap, hv, hs, ?_, ?_⟩
  · intro P
    exact ⟨1, one_ne_zero, by rw [one_smul]; exact hT P⟩
  · intro P
    exact ⟨1, one_ne_zero, by rw [one_smul]; exact hB P⟩

#print axioms seven_model
#print axioms sharp_model_equiv
#print axioms sharp_model

end CompactDualSpectrum.Plane
