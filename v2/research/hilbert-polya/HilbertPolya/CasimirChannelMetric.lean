import HilbertPolya.CriticalLineEnergyNecessity
import HilbertPolya.FourChannelMetric

/-!
The proposed Casimir-root ratio inserted into the existing four-channel
matrix, with its exact closure, Cayley and metric identities. This is a
calculated parameterization, not an identification with arithmetic zeros.
A final transfer theorem states the precise isometric intertwiner required
to obtain its standard metric from an actual return.
-/

noncomputable section
namespace HilbertPolya.CasimirChannelMetric
open scoped ComplexOrder
open Matrix HilbertPolya.ResponseJet HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.FourChannelReturn HilbertPolya.FourChannelMetric

def casimirChannel (s : ℂ) : ℂ := s / (1-s)
def casimirReciprocalChannel (s : ℂ) : ℂ := (1-s) / s

def casimirCycleMatrix (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  cycleMatrix (casimirChannel s) (casimirReciprocalChannel s)

theorem casimirChannel_mul_reciprocal (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    casimirChannel s * casimirReciprocalChannel s = 1 := by
  have h1s : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  simp only [casimirChannel, casimirReciprocalChannel]
  field_simp

theorem casimirCycleMatrix_fourth_eq_one (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    casimirCycleMatrix s ^ 4 = 1 :=
  cycleMatrix_fourth_eq_one _ _ (casimirChannel_mul_reciprocal s hs0 hs1)

/-- The full Cayley quotient, including its denominator. -/
theorem casimirChannel_cayley (s : ℂ) (hs1 : s ≠ 1) :
    (casimirChannel s - 1) / (casimirChannel s + 1) = 2*(s-1/2) := by
  have h1s : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hn : casimirChannel s - 1 = (2*s-1)/(1-s) := by
    dsimp [casimirChannel]
    field_simp
    ring
  have hd : casimirChannel s + 1 = 1/(1-s) := by
    dsimp [casimirChannel]
    field_simp
    ring
  rw [hn, hd]
  field_simp

/-- The correct Cayley variable is the Hamiltonian eigenvalue -i(s-1/2),
not the scale eigenvalue s-1/2 with an additional factor i. -/
theorem casimirChannel_hamiltonian_cayley (s : ℂ) :
    casimirChannel s =
      (1/2 + Complex.I * (-Complex.I * (s-1/2))) /
        (1/2 - Complex.I * (-Complex.I * (s-1/2))) := by
  have h : Complex.I * (-Complex.I * (s-1/2)) = s-1/2 := by
    ring_nf
    norm_num [Complex.I_sq]
  rw [h]
  dsimp [casimirChannel]
  congr 1 <;> ring

theorem casimirChannel_cayley_square (s : ℂ) (hs1 : s ≠ 1) :
    ((casimirChannel s - 1) / (casimirChannel s + 1))^2 = casimir s + 1 := by
  rw [casimirChannel_cayley s hs1]
  dsimp [casimir]
  ring

theorem normSq_sub_normSq_one_sub (s : ℂ) :
    Complex.normSq s - Complex.normSq (1-s) = 2*s.re-1 := by
  simp [Complex.normSq_apply]
  ring

theorem casimirChannel_normSq_eq_one_iff (s : ℂ) (hs1 : s ≠ 1) :
    Complex.normSq (casimirChannel s) = 1 ↔ s.re = 1/2 := by
  have h1s : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hn : Complex.normSq (1-s) ≠ 0 := by
    exact ne_of_gt (Complex.normSq_pos.mpr h1s)
  rw [casimirChannel, map_div₀, div_eq_iff hn, one_mul]
  have h := normSq_sub_normSq_one_sub s
  constructor <;> intro he <;> linarith

theorem casimirCycleMatrix_unitary_iff_critical_line
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 ↔
      s.re = 1/2 := by
  rw [casimirCycleMatrix, reciprocal_metric_iff_normSq _ _
    (casimirChannel_mul_reciprocal s hs0 hs1)]
  exact casimirChannel_normSq_eq_one_iff s hs1

/-- The threshold is separated explicitly: s≠1/2 is not itself nonreality. -/
theorem positive_energy_of_four_channel_metric
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hthreshold : s ≠ 1/2)
    (hmetric : (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1) :
    AdmitsPositiveEnergy (casimir s) := by
  have hr := (casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1).mp hmetric
  apply (positive_energy_iff_critical_line s).mpr
  refine ⟨hr, ?_⟩
  intro hi
  apply hthreshold
  apply Complex.ext <;> simp [hr, hi]

/-- The reciprocal entries change the basis, not the four return eigenvalues. -/
theorem casimirCycleMatrix_characteristic (s z : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (Matrix.diagonal (fun _ : Fin 4 => z) - casimirCycleMatrix s).det = z^4-1 := by
  rw [casimirCycleMatrix, cycleMatrix_characteristic,
    casimirChannel_mul_reciprocal s hs0 hs1]

/-- The metric induced by the existing reciprocal gauge transformation. -/
def reciprocalGram (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1,1,(Complex.normSq c : ℂ),(Complex.normSq c : ℂ)]

theorem reciprocalGram_posDef (c : ℂ) (hc : c ≠ 0) : (reciprocalGram c).PosDef := by
  rw [reciprocalGram, Matrix.posDef_diagonal_iff]
  have hpos : (0 : ℂ) < (Complex.normSq c : ℂ) := by
    exact_mod_cast (Complex.normSq_pos.mpr hc)
  intro i
  fin_cases i
  · norm_num
  · norm_num
  · exact hpos
  · exact hpos

/-- Every reciprocal cycle preserves its pulled-back positive metric. This
is distinct from preservation of the fixed standard metric. -/
theorem cycleMatrix_reciprocalGram (c d : ℂ) (hcd : c*d = 1) :
    (cycleMatrix c d).conjTranspose * reciprocalGram c * cycleMatrix c d =
      reciprocalGram c := by
  have hleft : (starRingEnd ℂ) d * ((starRingEnd ℂ) c * c) * d = 1 := by
    calc
      (starRingEnd ℂ) d * ((starRingEnd ℂ) c * c) * d =
          (starRingEnd ℂ) (c*d) * (c*d) := by
        simp only [map_mul]
        ring
      _ = 1 := by rw [hcd]; simp
  have hnorm : (Complex.normSq c : ℂ) = (starRingEnd ℂ) c*c :=
    Complex.normSq_eq_conj_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reciprocalGram, cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, hnorm, hleft]

/-- An arbitrary positive invariant metric exists even away from the line;
the standard-metric restriction is therefore an essential identification. -/
theorem casimirCycleMatrix_has_positive_metric (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ, G.PosDef ∧
      (casimirCycleMatrix s).conjTranspose * G * casimirCycleMatrix s = G := by
  have hc : casimirChannel s ≠ 0 :=
    div_ne_zero hs0 (sub_ne_zero.mpr hs1.symm)
  exact ⟨reciprocalGram (casimirChannel s), reciprocalGram_posDef _ hc,
    cycleMatrix_reciprocalGram _ _ (casimirChannel_mul_reciprocal s hs0 hs1)⟩

/-- Pulling back an actual preserved metric along an isometric coefficient
map transfers unitarity. The intertwining identifies the SAME operator. -/
theorem standard_metric_of_isometric_intertwiner {n : ℕ}
    (G R : Matrix (Fin n) (Fin n) ℂ) (J : Matrix (Fin n) (Fin 4) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hR : R.conjTranspose * G * R = G)
    (hJ : J.conjTranspose * G * J = 1)
    (htransport : R * J = J * M) : M.conjTranspose * M = 1 := by
  calc
    M.conjTranspose * M = M.conjTranspose * (J.conjTranspose * G * J) * M := by
      rw [hJ]
      simp
    _ = (J*M).conjTranspose * G * (J*M) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (R*J).conjTranspose * G * (R*J) := by rw [htransport]
    _ = J.conjTranspose * (R.conjTranspose * G * R) * J := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hR]; exact hJ

/-- The candidate positivity follows from an actual isometric intertwining,
with neither positivity nor a parameter identification silently inferred. -/
theorem positive_energy_of_isometric_intertwiner {n : ℕ}
    (G R : Matrix (Fin n) (Fin n) ℂ) (J : Matrix (Fin n) (Fin 4) ℂ)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hthreshold : s ≠ 1/2)
    (hR : R.conjTranspose * G * R = G)
    (hJ : J.conjTranspose * G * J = 1)
    (htransport : R * J = J * casimirCycleMatrix s) :
    AdmitsPositiveEnergy (casimir s) :=
  positive_energy_of_four_channel_metric s hs0 hs1 hthreshold
    (standard_metric_of_isometric_intertwiner G R J _ hR hJ htransport)

end HilbertPolya.CasimirChannelMetric
