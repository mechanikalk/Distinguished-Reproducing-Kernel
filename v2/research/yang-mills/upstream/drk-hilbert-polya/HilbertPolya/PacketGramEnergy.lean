import HilbertPolya.CriticalLineEnergyNecessity
import HilbertPolya.BalancedCoherentPacket

/-!
The fixed even/odd packet Gram metric and the formal response band.

The selected Gram matrix is an actual principal submatrix of
`BalancedCoherentPacket.contentKernelGram`, on its `evenX` and `oddX`
channels. Its positivity needs no spectral hypothesis. Adjointness of the
response Hamiltonian in this fixed metric remains an explicit hypothesis:
it forces the single frequency square `1489/3136`, a stronger condition than
membership in the critical line. No arithmetic-zero admission or transport
intertwining is asserted here.
-/

noncomputable section
namespace HilbertPolya.PacketGramEnergy

open HilbertPolya.ResponseJet HilbertPolya.CriticalLineEnergyNecessity
open scoped ComplexOrder

/-- A fixed real diagonal Gram matrix on two channels. -/
def twoChannelGram (α₀ α₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(α₀ : ℂ), (α₁ : ℂ)]

theorem twoChannelGram_posDef_iff (α₀ α₁ : ℝ) :
    (twoChannelGram α₀ α₁).PosDef ↔ 0 < α₀ ∧ 0 < α₁ := by
  simp [twoChannelGram, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]

/-- Normalization retains the fixed ratio of the original channel norms. -/
theorem twoChannelGram_normalized (α₀ α₁ : ℝ) (hα₁ : α₁ ≠ 0) :
    twoChannelGram α₀ α₁ = (α₁ : ℂ) • diagonalEnergy (α₀ / α₁) := by
  have hn : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoChannelGram, diagonalEnergy]
  field_simp

theorem fixed_gram_adjoint_iff (μ : ℂ) (α₀ α₁ : ℝ) (hα₁ : α₁ ≠ 0) :
    (generalHamiltonian μ).conjTranspose * twoChannelGram α₀ α₁ =
        twoChannelGram α₀ α₁ * generalHamiltonian μ ↔
      EnergyAdjoint μ (α₀ / α₁) := by
  rw [twoChannelGram_normalized α₀ α₁ hα₁, Matrix.mul_smul, Matrix.smul_mul]
  have hn : (α₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₁
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h
    exact mul_left_cancel₀ hn hij
  · intro h
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (α₁ : ℂ) • M) h

/-- The positive weight is derived from the Gram matrix; adjointness is required. -/
theorem positive_energy_of_fixed_gram_adjoint
    (μ : ℂ) (α₀ α₁ : ℝ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hadj : (generalHamiltonian μ).conjTranspose * twoChannelGram α₀ α₁ =
      twoChannelGram α₀ α₁ * generalHamiltonian μ) :
    AdmitsPositiveEnergy μ :=
  ⟨α₀ / α₁, div_pos hα₀ hα₁,
    (fixed_gram_adjoint_iff μ α₀ α₁ (ne_of_gt hα₁)).mp hadj⟩

/-- The content indices of the actual `evenX` and `oddX` sections. -/
def nativeChannel : Fin 2 → Fin 4 := ![0, 2]

/-- The principal submatrix of the already computed packet kernel Gram matrix. -/
def nativePacketGram : Matrix (Fin 2) (Fin 2) ℂ :=
  BalancedCoherentPacket.contentKernelGram.submatrix nativeChannel nativeChannel

def nativeEvenWeight : ℝ := 1489 / 3375

def nativeOddWeight : ℝ := 3136 / 3375

theorem nativePacketGram_formula :
    nativePacketGram = twoChannelGram nativeEvenWeight nativeOddWeight := by
  rw [nativePacketGram, BalancedCoherentPacket.contentKernelGram_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.submatrix, nativeChannel, twoChannelGram, Matrix.diagonal,
      nativeEvenWeight, nativeOddWeight, Matrix.cons_val_two] <;> decide

theorem native_weights_pos : 0 < nativeEvenWeight ∧ 0 < nativeOddWeight := by
  norm_num [nativeEvenWeight, nativeOddWeight]

theorem native_energy_weight_eq : nativeEvenWeight / nativeOddWeight = 1489 / 3136 := by
  norm_num [nativeEvenWeight, nativeOddWeight]

theorem nativePacketGram_posDef : nativePacketGram.PosDef := by
  rw [nativePacketGram_formula, twoChannelGram_posDef_iff]
  exact native_weights_pos

/-- Exact fixed-metric constraint, using the existing Casimir-band Hamiltonian. -/
theorem nativePacketGram_adjoint_iff (s : ℂ) :
    (generalHamiltonian (casimir s)).conjTranspose * nativePacketGram =
        nativePacketGram * generalHamiltonian (casimir s) ↔
      -(s - 1 / 2)^2 = (1489 / 3136 : ℂ) := by
  rw [nativePacketGram_formula,
    fixed_gram_adjoint_iff _ _ _ (ne_of_gt native_weights_pos.2),
    native_energy_weight_eq, energyAdjoint_casimir_iff]
  push_cast
  rfl

/-- A fixed Gram ratio selects a single frequency square, not the whole axis. -/
theorem nativePacketGram_adjoint_iff_frequency (s : ℂ) :
    (generalHamiltonian (casimir s)).conjTranspose * nativePacketGram =
        nativePacketGram * generalHamiltonian (casimir s) ↔
      s.re = 1 / 2 ∧ s.im^2 = 1489 / 3136 := by
  rw [nativePacketGram_adjoint_iff]
  constructor
  · intro h
    have hw : (0 : ℝ) < 1489 / 3136 := by norm_num
    have hadj : EnergyAdjoint (casimir s) (1489 / 3136) := by
      apply (energyAdjoint_casimir_iff s _).mpr
      push_cast
      exact h
    exact ⟨((positive_energy_iff_critical_line s).mp ⟨_, hw, hadj⟩).1,
      (energy_weight_unique s _ hw hadj).symm⟩
  · rintro ⟨hr, hi⟩
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im, hr]
    nlinarith [hi]

theorem positive_energy_of_native_packet_gram_adjoint (s : ℂ)
    (hadj : (generalHamiltonian (casimir s)).conjTranspose * nativePacketGram =
      nativePacketGram * generalHamiltonian (casimir s)) :
    AdmitsPositiveEnergy (casimir s) := by
  rw [nativePacketGram_formula] at hadj
  exact positive_energy_of_fixed_gram_adjoint _ _ _
    native_weights_pos.1 native_weights_pos.2 hadj

/-- The first native endpoint has Casimir value `-6` (identified in
`NoncompactBoundaryZeros.projectorResponse_one_zero_iff`). Its required
energy weight is `5/4`, which differs from this fixed packet's `1489/3136`.
Thus native endpoint admission cannot universally supply adjointness in
this particular fixed Gram matrix. No endpoint-module import is needed
for the exact matrix obstruction. -/
theorem nativePacketGram_not_adjoint_at_first_endpoint :
    ¬ (generalHamiltonian (-6)).conjTranspose * nativePacketGram =
      nativePacketGram * generalHamiltonian (-6) := by
  rw [nativePacketGram_formula,
    fixed_gram_adjoint_iff _ _ _ (ne_of_gt native_weights_pos.2),
    native_energy_weight_eq, energyAdjoint_iff]
  norm_num

end HilbertPolya.PacketGramEnergy
