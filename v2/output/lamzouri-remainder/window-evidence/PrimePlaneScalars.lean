import PrimePlaneConic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A complex conic on which nonzero scalars act diagonally

An abstract additive identification with the residue field lets the unit
group act by multiplication. A faithful multiplicative character, extended
at zero, transports that action to the parameter of the conic [1 : z : z²].
The identification is noncomputable. This model imposes no condition on
the action of translations.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩

/-- Extend an abstract isomorphism from the units of a finite field onto
complex roots of unity by mapping zero to zero. -/
theorem faithful_character (F : Type*) [Field F] [Finite F] :
    ∃ χ : MulChar F ℂ, Function.Injective χ := by
  let m := Nat.card Fˣ
  letI : NeZero m := ⟨Nat.card_pos.ne'⟩
  have hcard : Nat.card Fˣ = Nat.card (rootsOfUnity m ℂ) := by
    rw [Nat.card_eq_fintype_card (α := ↥(rootsOfUnity m ℂ)), Complex.card_rootsOfUnity]
  let e : Fˣ ≃* rootsOfUnity m ℂ := mulEquivOfCyclicCardEq hcard
  let φ : Fˣ →* ℂˣ := (rootsOfUnity m ℂ).subtype.comp e.toMonoidHom
  have hφ : Function.Injective φ := Subtype.coe_injective.comp e.injective
  let χ := MulChar.ofUnitHom φ
  have hu (x : F) (hx : x ≠ 0) : χ x ≠ 0 := ((isUnit_iff_ne_zero.mpr hx).map χ).ne_zero
  refine ⟨χ, ?_⟩
  intro x y h
  by_cases hx : x = 0
  · rw [hx, χ.map_zero] at h
    exact hx.trans (by_contra fun hy => hu y (Ne.symm hy) h.symm)
  by_cases hy : y = 0
  · rw [hy, χ.map_zero] at h
    exact (hu x hx h).elim
  have eq : χ ↑(Units.mk0 x hx) = χ ↑(Units.mk0 y hy) := h
  unfold χ at eq
  rw [MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe] at eq
  exact congrArg Units.val (hφ (Units.ext eq))

/-- A single injective conic parameter intertwines every scalar with
multiplication by the corresponding complex character value. -/
theorem exists_scalar_parameter :
    ∃ (z : P256.E.Point → ℂ) (χ : MulChar (ZMod nR) ℂ),
      Function.Injective z ∧ z 0 = 0 ∧ Function.Injective χ ∧
      ∀ (k : ℕ) P, z (k • P) = χ (k : ZMod nR) * z P := by
  have hg : ∀ P, P ∈ AddSubgroup.zmultiples basePoint := by
    rw [base_generates]
    exact fun _ => AddSubgroup.mem_top _
  let e : P256.E.Point ≃+ ZMod nR := (zmodAddEquivOfGenerator hg card_points).symm
  obtain ⟨χ, hχ⟩ := faithful_character (ZMod nR)
  refine ⟨fun P => χ (e P), χ, hχ.comp e.injective, ?_, hχ, ?_⟩
  · simp only [map_zero, χ.map_zero]
  · intro k P
    simp only [map_nsmul, nsmul_eq_mul, map_mul]

/-- One representation in three homogeneous coordinates for all nonzero
scalar actions, with one invertible diagonal map for each scalar. -/
theorem exists_scalar_model :
    ∃ v : P256.E.Point → Fin 3 → ℂ, (∀ P, v P ≠ 0) ∧
      (∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q) ∧
      ∀ k : ℕ, (k : ZMod nR) ≠ 0 → ∃ L : Module.End ℂ (Fin 3 → ℂ),
        Function.Bijective L ∧ ∀ P, L (v P) = v (k • P) := by
  obtain ⟨z, χ, hz, _, _, h⟩ := exists_scalar_parameter
  refine ⟨fun P => conicVec (z P), fun P => conic_nonzero (z P), ?_, ?_⟩
  · intro P Q _ _ he
    exact hz (conic_separates he.symm)
  · intro k hk
    have hu : χ (k : ZMod nR) ≠ 0 := ((isUnit_iff_ne_zero.mpr hk).map χ).ne_zero
    refine ⟨conicDiag _, conicDiag_bijective hu, ?_⟩
    intro P
    simp only [conicDiag_apply, h k P]

/-- Projectively, the image lies on one conic. All nonzero scalar maps
are diagonal in the same basis, and the origin maps to [1 : 0 : 0]. -/
theorem exists_scalar_conic :
    ∃ c : P256.E.Point → CP2, Function.Injective c ∧ c 0 = conicPoint 0 ∧
      ∀ k : ℕ, (k : ZMod nR) ≠ 0 → ∃ (u : ℂ) (hu : u ≠ 0), ∀ P,
        Projectivization.map (conicDiag u) (conicDiag_bijective hu).1 (c P) = c (k • P) := by
  obtain ⟨z, χ, hz, hz0, _, h⟩ := exists_scalar_parameter
  refine ⟨fun P => conicPoint (z P), conic_injective.comp hz, congrArg conicPoint hz0, ?_⟩
  intro k hk
  have hu : χ (k : ZMod nR) ≠ 0 := ((isUnit_iff_ne_zero.mpr hk).map χ).ne_zero
  refine ⟨_, hu, ?_⟩
  intro P
  exact (conic_translate hu (z P)).trans (congrArg conicPoint (h k P).symm)

#print axioms faithful_character
#print axioms exists_scalar_parameter
#print axioms exists_scalar_model
#print axioms exists_scalar_conic

end CompactDualSpectrum.Plane
