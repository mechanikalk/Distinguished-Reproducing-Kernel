import PrimeTightPeriod
import PrimeTightDirect

/-!
# A necessary period in the coordinate field

If an injective map into projective space realizes doubling by one matrix,
its cyclotomic coordinate field must account for each large prime divisor
of the doubling period. The test applies to all representatives in that
field and places no condition on the entries of the matrix itself.
-/

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Three (oddField coprime_irreducible)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- In dimension d, every prime divisor q > d+1 of the doubling period
must divide the common cyclotomic period m of the coordinates. -/
theorem necessary_period {d m q : ℕ} {ζ : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m)
    (hq : Nat.Prime q) (hqdiv : q ∣ (nR - 1) / 2) (hsmall : d < q - 1)
    (v : P256.E.Point → Fin d → ℂ) (hv : ∀ P j, v P j ∈ oddField ζ)
    (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P)) :
    q ∣ m := by
  by_contra habs
  have hi := coprime_irreducible hm hq.pos (hq.coprime_iff_not_dvd.mpr habs).symm hz
  exact hsmall.not_ge (period_bound hq hqdiv hi v hv hn sep T step)

/-- The common field includes i and both the field and group phases. -/
noncomputable def nativeField : Subfield ℂ := Direct.cyclo (pR * nR)

theorem native_membership {a b : ℂ} (ha : a^pR = 1) (hb : b^nR = 1) :
    a ∈ nativeField ∧ b ∈ nativeField ∧ Complex.I ∈ nativeField := by
  have ho : Odd (pR * nR) := Nat.odd_iff.mpr (by decide +kernel)
  refine ⟨Direct.cyclo_root_mem ho ?_,Direct.cyclo_root_mem ho ?_,Direct.cyclo_I_mem ho⟩
  · rw [pow_mul, ha, one_pow]
  · rw [Nat.mul_comm, pow_mul, hb, one_pow]

/-- The certified prime factor 71 suffices for both proposed dimensions. -/
theorem native_bound {d : ℕ} (v : P256.E.Point → Fin d → ℂ)
    (hv : ∀ P j, v P j ∈ nativeField) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P)) :
    70 ≤ d := by
  have hq : Nat.Prime 71 := by decide +kernel
  have hd : 71 ∣ (nR - 1) / 2 := by decide +kernel
  have hc : Nat.Coprime (4 * (pR * nR)) 71 :=
    (hq.coprime_iff_not_dvd.mpr (by decide +kernel)).symm
  have hm : 0 < 4 * (pR * nR) := by decide +kernel
  have hi : Irreducible (Polynomial.cyclotomic 71 ↥nativeField) :=
    coprime_irreducible hm hq.pos hc (Complex.isPrimitiveRoot_exp _ hm.ne')
  exact period_bound hq hd hi v hv hn sep T step

theorem no_native_projective (v : P256.E.Point → Fin 4 → ℂ)
    (hv : ∀ P j, v P j ∈ nativeField) (hi : Function.Injective v)
    (T : Module.End ℂ (Fin 5 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (hom (v P)) = s • hom (v ((2 : ℕ) • P)) := by
  intro step
  have hmem (P : P256.E.Point) (j : Fin 5) : hom (v P) j ∈ nativeField := by
    fin_cases j
    · exact nativeField.one_mem
    · exact hv P 0
    · exact hv P 1
    · exact hv P 2
    · exact hv P 3
  exact (by decide : ¬ 70 ≤ (5:ℕ)) (native_bound (hom ∘ v) hmem
    (fun P => hom_ne_zero (v P)) (fun _ _ _ _ he => hi (hom_sep he)) T step)

theorem no_native_affine (v : P256.E.Point → Fin 4 → ℂ)
    (hv : ∀ P j, v P j ∈ nativeField) (hi : Function.Injective v)
    (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ) :
    ¬ ∀ P, T (v P) + b = v ((2 : ℕ) • P) := by
  intro step
  obtain ⟨S,hS⟩ := affine_to_block v (fun P => (2 : ℕ) • P) T b step
  exact no_native_projective v hv hi S (fun P => ⟨1,one_ne_zero,by rw [one_smul,hS]⟩)

theorem kernel_native (P : P256.E.Point) (j : Fin 4) : kernelVector P j ∈ nativeField := by
  rw [kernel_exact]
  exact Direct.cyclo_gauss_mem (Nat.odd_iff.mpr (by decide +kernel)) _ _

theorem kernel_no_double (T : Module.End ℂ (Fin 4 → ℂ)) (b : Fin 4 → ℂ) :
    ¬ ∀ P, T (kernelVector P) + b = kernelVector ((2 : ℕ) • P) :=
  no_native_affine kernelVector kernel_native kernel_injective T b

theorem hom_kernel_no_double (T : Module.End ℂ (Fin 5 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (hom (kernelVector P)) =
      s • hom (kernelVector ((2 : ℕ) • P)) :=
  no_native_projective kernelVector kernel_native kernel_injective T

#print axioms necessary_period
#print axioms native_membership
#print axioms native_bound
#print axioms no_native_projective
#print axioms no_native_affine
#print axioms kernel_native
#print axioms kernel_no_double
#print axioms hom_kernel_no_double

end CompactDualSpectrum.Tight

