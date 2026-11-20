import HilbertPolya.ReturnDilationCompatibility

/-!
The compact energy used in the native arithmetic heat trace and the
noncompact boost act on the same polynomial core. Their commutator is a
raising-plus-lowering differential, not a scalar rescaling of the energy.
These are calculated identities of the existing operators, not additional
conditions on reproductive admission.
-/
noncomputable section
namespace HilbertPolya.NativeHeatBoost

open HilbertPolya.ReturnDilationCompatibility

/-- The shifted total degree appearing in the native heat readout. -/
def energy : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p =>
    ((p.1 + p.2 + 2 : ℕ) : ℂ) • basis p.1 p.2)

/-- The sum of the raising and lowering terms of the native boost. -/
def companion : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun p =>
    ((p.1 + p.2 + 3 : ℕ) : ℂ) • basis (p.1 + 1) p.2 +
      (p.1 : ℂ) • basis (p.1 - 1) p.2)

theorem energy_basis (m n : ℕ) :
    energy (basis m n) = ((m + n + 2 : ℕ) : ℂ) • basis m n := by
  simp [energy, basis, Finsupp.linearCombination_single]

theorem companion_basis (m n : ℕ) :
    companion (basis m n) =
      ((m + n + 3 : ℕ) : ℂ) • basis (m + 1) n +
        (m : ℂ) • basis (m - 1) n := by
  simp [companion, basis, Finsupp.linearCombination_single]

/-- The actual quarter return preserves total degree and hence energy. -/
theorem return_energy : returnMap.comp energy = energy.comp returnMap := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m, n⟩
  ext j
  simp [energy, returnMap, basis, Finsupp.linearCombination_single,
    Finsupp.single_apply]
  split_ifs <;> ring

/-- On the common polynomial core, `[B,E] = -(A₊+A₋)`. -/
theorem boost_energy : boost.comp energy - energy.comp boost = -companion := by
  apply Finsupp.lhom_ext
  intro p c
  rcases p with ⟨m, n⟩
  cases m with
  | zero =>
    ext j
    simp [energy, boost, companion, basis, Finsupp.linearCombination_single,
      Finsupp.single_apply]
    split_ifs <;> ring
  | succ m =>
    ext j
    simp [energy, boost, companion, basis, Finsupp.linearCombination_single,
      Finsupp.single_apply]
    split_ifs <;> ring

theorem energy_vacuum : energy (basis 0 0) = (2 : ℂ) • basis 0 0 := by
  simpa using energy_basis 0 0

theorem companion_vacuum : companion (basis 0 0) = (3 : ℂ) • basis 1 0 := by
  simp [companion_basis]

theorem boost_energy_vacuum :
    (boost.comp energy - energy.comp boost) (basis 0 0) =
      (-3 : ℂ) • basis 1 0 := by
  rw [boost_energy]
  simp [companion_vacuum]

/-- The native boost cannot be the infinitesimal scalar dilation of this
compact energy, for any complex scaling rate. -/
theorem no_scalar_energy_dilation (c : ℂ) :
    boost.comp energy - energy.comp boost ≠ c • energy := by
  intro h
  have hc := congrArg (fun L : Core →ₗ[ℂ] Core => L (basis 0 0) (1, 0)) h
  dsimp only at hc
  rw [boost_energy_vacuum] at hc
  change ((-3 : ℂ) • basis 1 0) (1, 0) =
    (c • energy (basis 0 0)) (1, 0) at hc
  rw [energy_vacuum] at hc
  norm_num [basis, Finsupp.single_apply] at hc

end HilbertPolya.NativeHeatBoost
