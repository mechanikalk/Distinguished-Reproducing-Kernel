import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
Basis-independent Hilbert--Schmidt energy and the positive diagonal trace of T* T.
The value is in ENNReal so divergent sums are infinity, not the default value of
an unsummable real tsum. This is spectral infrastructure, not the Selberg trace formula.
-/

noncomputable section

open scoped InnerProductSpace ENNReal

namespace SelbergZeta

variable {ι κ η E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem hasSum_norm_inner_sq (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i ↦ ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)

theorem tsum_enorm_inner_sq (b : HilbertBasis ι ℂ E) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
    (hasSum_norm_inner_sq b x).summable, (hasSum_norm_inner_sq b x).tsum_eq]

def hilbertSchmidtEnergy (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)

variable [CompleteSpace E] [CompleteSpace F]

theorem hilbertSchmidtEnergy_eq_adjoint (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ F) (T : E →L[ℂ] F) :
    hilbertSchmidtEnergy b T = hilbertSchmidtEnergy c T.adjoint := by
  unfold hilbertSchmidtEnergy
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) := by
      apply tsum_congr
      intro i
      exact (tsum_enorm_inner_sq c (T (b i))).symm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) :=
      ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (T.adjoint (c j))‖ ^ 2) := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro i
      rw [← T.adjoint_inner_left, norm_inner_symm]
    _ = _ := by
      apply tsum_congr
      intro j
      exact tsum_enorm_inner_sq b (T.adjoint (c j))

/-- Neither the value nor finiteness of Hilbert--Schmidt energy depends on a basis. -/
theorem hilbertSchmidtEnergy_basis_independent (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ E) (T : E →L[ℂ] F) :
    hilbertSchmidtEnergy b T = hilbertSchmidtEnergy c T := by
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℂ F
  exact (hilbertSchmidtEnergy_eq_adjoint b d T).trans
    (hilbertSchmidtEnergy_eq_adjoint c d T).symm

omit [CompleteSpace E] [CompleteSpace F] in
theorem hilbertSchmidtEnergy_ne_top_iff (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) :
    hilbertSchmidtEnergy b T ≠ ∞ ↔ Summable (fun i ↦ ‖T (b i)‖ ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_ne_top⟩
  have h' := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h'

/-- The diagonal trace of T* T equals Hilbert--Schmidt energy, also when infinite. -/
theorem positive_diagonal_trace_eq_energy (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) :
    (∑' i, ENNReal.ofReal ((inner ℂ (b i) ((T.adjoint ∘L T) (b i))).re)) =
      hilbertSchmidtEnergy b T := by
  unfold hilbertSchmidtEnergy
  apply tsum_congr
  intro i
  congr 1
  exact (T.apply_norm_sq_eq_inner_adjoint_right (b i)).symm

end SelbergZeta
