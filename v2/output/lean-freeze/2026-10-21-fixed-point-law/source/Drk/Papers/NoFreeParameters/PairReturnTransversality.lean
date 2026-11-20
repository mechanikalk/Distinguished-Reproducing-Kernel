import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection
import Drk.Papers.NoFreeParameters.BackwardReturnSelection
import Drk.Papers.NoFreeParameters.GlobalReturnSelection
import Drk.Papers.NoFreeParameters.PresentationDecodedRank
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Transversality from the conjunction already governing a calculated single-pair
return. The full nonzero quadratic of Q = A + trace(A) I forces A nonsingular
by the existing shifted-quadratic theorem. If Q preserved the line of its own
first defining vector u, the pair formula would force v onto that same line,
making A singular. Thus transverse response is a result, not another premise.

The finite two-term endpoint additionally uses its existing nonzero mixing
coefficient. Local exact kernel return supplies its quadratic. The recursive
constructor endpoint obtains Q squared = -I from its reproductive branch,
without separate metric, determinant, trace or nonzero-generator inputs.
These transverse conclusions retain the explicit candidate range m ≥ 2;
the unrestricted upper-bound theorem does not supply that lower bound.

These are consequences of the SAME identified single-pair return. The
GlobalReturnSelection constructor leaves the whole-state `next` arbitrary;
its computed response Q u is identified with an actual produced section
only after calculating the same presentation values. The final theorem
makes that stage calculation explicit and derives the noncollinear decoded
output from it, with no new rank or transverse-motion premise. No claim that every abstract proposal uses
this return formula is made.
-/

noncomputable section
namespace Drk.FPL.PairReturnTransversality
open Matrix CommutatorSelection
open scoped ComplexOrder

-- Review role: SUPPORT | PairReturnTransversality.pairBlock_collinear_det_zero
private theorem pairBlock_collinear_det_zero {m : ℕ} (hm : 2 ≤ m) (u : Fin m → ℂ) (c : ℂ) :
    (pairBlock u (c • u)).det = 0 := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have heq : pairBlock u (c • u) =
      Matrix.vecMulVec u (fun j => (star c - c) * star (u j)) := by
    ext i j
    simp [pairBlock, Matrix.vecMulVec]
    ring
  rw [heq]
  exact Matrix.det_vecMulVec _ _

/-- The actual pair-generated return cannot preserve the line of its own
first defining vector when the pair block is nonsingular. -/
-- Review role: BRIDGE | PairReturnTransversality.noncollinear_of_pairBlock_det
theorem noncollinear_of_pairBlock_det {m : ℕ} (hm : 2 ≤ m) (u v : Fin m → ℂ)
    (hdet : (pairBlock u v).det ≠ 0) :
    ¬ ∃ lam : ℂ, (tangentGenerator u v).mulVec u = lam • u := by
  have hu : u ≠ 0 := by
    intro hu
    apply hdet
    have hz : pairBlock u v = 0 := by
      ext i j
      simp [pairBlock, hu]
    rw [hz]
    exact Matrix.det_zero ⟨⟨0, by omega⟩⟩
  let s : ℂ := ∑ j, star (u j) * u j
  let t : ℂ := ∑ j, star (v j) * u j
  have hs : s ≠ 0 := by
    intro hz
    apply hu
    exact dotProduct_star_self_eq_zero.mp hz
  rintro ⟨lam, hact⟩
  have heq : t • u - s • v + (pairBlock u v).trace • u = lam • u := by
    simpa only [tangentGenerator, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, pairBlock_mulVec] using hact
  have hv : v = ((t + (pairBlock u v).trace - lam) / s) • u := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    apply (mul_left_cancel₀ hs)
    field_simp
    linear_combination -hi
  apply hdet
  rw [hv]
  exact pairBlock_collinear_det_zero hm u _

/-- Full nonzero trace-corrected quadratic return derives the transverse
witness; there is no separate trace-balance or transverse-motion premise. -/
-- Review role: BRIDGE | PairReturnTransversality.noncollinear_of_tangent_quadratic
theorem noncollinear_of_tangent_quadratic {m : ℕ} (hm : 2 ≤ m) (u v : Fin m → ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1) :
    ¬ ∃ lam : ℂ, (tangentGenerator u v).mulVec u = lam • u := by
  exact noncollinear_of_pairBlock_det hm u v
    (QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic
      (pairBlock u v) c hc hquad)

/-- A nonzero two-term mixing coefficient transfers the generator witness
into the actual finite return, without a new transverse-response premise. -/
-- Review role: BRIDGE | PairReturnTransversality.noncollinear_twoTerm_of_tangent_quadratic
theorem noncollinear_twoTerm_of_tangent_quadratic {m : ℕ} (hm : 2 ≤ m)
    (u v : Fin m → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = c • 1)
    (a b : ℝ) (hb : b ≠ 0) :
    ¬ ∃ lam : ℂ,
      (BackwardReturnSelection.twoTerm (tangentGenerator u v) a b).mulVec u = lam • u := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rintro ⟨lam, hact⟩
  apply noncollinear_of_tangent_quadratic hm u v c hc hquad
  refine ⟨(lam - (a : ℂ)) / (b : ℂ), ?_⟩
  have heq : (a : ℂ) • u + (b : ℂ) • (tangentGenerator u v).mulVec u = lam • u := by
    simpa only [BackwardReturnSelection.twoTerm, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] using hact
  ext i
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  apply mul_left_cancel₀ hbC
  field_simp
  linear_combination hi

section LocalReturn
open Filter Topology

/-- The quadratic and its nonzero coefficient are obtained from local return
of the same canonical kernel and the already nonzero skew response. -/
-- Review role: BRIDGE | PairReturnTransversality.noncollinear_twoTerm_of_local_kernel_return
theorem noncollinear_twoTerm_of_local_kernel_return (compact : Bool) {m : ℕ} (hm : 2 ≤ m)
    (u v : Fin m → ℂ)
    (hne : tangentGenerator u v ≠ 0) {a b : ℝ} (hb : b ≠ 0)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin m → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin m → ℂ),
      KernelJetCarrier.kernel compact (m + 1)
        ((BackwardReturnSelection.twoTerm (tangentGenerator u v) a b).mulVec z)
        ((BackwardReturnSelection.twoTerm (tangentGenerator u v) a b).mulVec w) =
      KernelJetCarrier.kernel compact (m + 1) z w) :
    ¬ ∃ lam : ℂ,
      (BackwardReturnSelection.twoTerm (tangentGenerator u v) a b).mulVec u = lam • u := by
  have hskew := KernelJetGenerator.tangentGenerator_skew u v
  have hquad := BackwardReturnSelection.quadratic_of_local_kernel_return
    compact (m + 1) (by omega) (tangentGenerator u v) hskew hb hreturn
  have hc := BackwardReturnSelection.coefficient_ne_zero
    (tangentGenerator u v) hskew hne hquad
  exact noncollinear_twoTerm_of_tangent_quadratic hm u v _ hc hquad a b hb

end LocalReturn

/-- The existing dimension-variable construction supplies its own full
quadratic from actual recursive kernel return. This concludes transversality
of its computed carrier response, without identifying arbitrary `next`
content with that response. -/
-- Review role: BRIDGE | PairReturnTransversality.noncollinear_of_reproductive_branch
theorem noncollinear_of_reproductive_branch
    (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) (hm : 2 ≤ m) :
    ¬ ∃ lam : ℂ, (tangentGenerator u v).mulVec u = lam • u := by
  apply noncollinear_of_tangent_quadratic hm u v (-1) (by norm_num)
  simpa using GlobalReturnSelection.quadratic_of_reproductive_branch
    compact m u v kernelIn extra next D B

section ProducedSections
open Filter Topology KernelJetCarrier SectionPresentationTransport

-- Review role: SUPPORT | PairReturnTransversality.scaled_noncollinear
private theorem scaled_noncollinear {n : ℕ} (u v : Fin n → ℂ)
    (hnon : ¬ ∃ lam : ℂ, v = lam • u) (r : ℂ) (hr : r ≠ 0) :
    ¬ ∃ lam : ℂ, r • v = lam • u := by
  rintro ⟨lam, h⟩
  apply hnon
  refine ⟨r⁻¹ * lam, ?_⟩
  calc
    v = r⁻¹ • (r • v) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    _ = (r⁻¹ * lam) • u := by rw [h, smul_smul]

/-- Decode a retained nonzero axial marker under the same calculated return.
The recursive branch supplies transversality, not a separately asserted rank. -/
-- Review role: BRIDGE | PairReturnTransversality.evaluated_noncollinear_of_reproductive_branch
theorem evaluated_noncollinear_of_reproductive_branch
    (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) (hm : 2 ≤ m) (r : ℂ) (hr : r ≠ 0)
    (e : Expansion compact (m + 1) (kernelSection compact (m + 1) (r • u))) :
    ¬ ∃ lam : ℂ, SectionFrameReconstruction.labelFromSection (m + 1)
      (evaluate compact (m + 1) (tangentGenerator u v)
        (kernelSection compact (m + 1) (r • u)) e) = lam • u := by
  rw [PresentationDecodedRank.label_of_evaluated_section compact (m + 1) (by omega),
    Matrix.mulVec_smul]
  exact scaled_noncollinear u _
    (noncollinear_of_reproductive_branch compact m u v kernelIn extra next D B hm) r hr

/-- Identify the actual produced marker through the SAME proposal's allowed
presentation values, then apply the branch-derived transverse witness.
The stage calculation is explicit; Realizes alone does not supply it. -/
-- Review role: BRIDGE | PairReturnTransversality.actual_decoded_noncollinear_of_reproductive_branch
theorem actual_decoded_noncollinear_of_reproductive_branch
    (compact : Bool) (m : ℕ) (u v : GlobalReturnSelection.Coordinate m)
    {State I : Type*} (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    [TopologicalSpace (GlobalReturnSelection.Kernel m × State)]
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) (hm : 2 ≤ m)
    (A : DRK.Analytic.Presentations State (GlobalReturnSelection.Kernel m × State) I)
    (l : Filter I) [NeBot l]
    (hreal : DRK.Analytic.Realizes A l
      (GlobalReturnSelection.proposal compact m u v kernelIn extra next))
    (s : State)
    (readout : GlobalReturnSelection.Kernel m × State →
      ((Fin m → ℂ) → ℂ)) (hreadout : Continuous readout)
    (q : A.presentation s) (r : ℂ) (hr : r ≠ 0)
    (e : I → Expansion compact (m + 1) (kernelSection compact (m + 1) (r • u)))
    (hcalc : ∀ᶠ j in l, readout (A.value s q j) =
      evaluate compact (m + 1) (tangentGenerator u v)
        (kernelSection compact (m + 1) (r • u)) (e j)) :
    ¬ ∃ lam : ℂ, SectionFrameReconstruction.labelFromSection (m + 1)
      (readout (GlobalReturnSelection.returnedKernel m u v kernelIn s, next s)) =
        lam • u := by
  have hlabel := PresentationDecodedRank.label_of_realized_output A l
    (GlobalReturnSelection.proposal compact m u v kernelIn extra next) hreal
    (GlobalReturnSelection.actual_output compact m u v kernelIn extra next s)
    readout hreadout q compact (m + 1) (by omega) (tangentGenerator u v)
    (r • u) e hcalc
  rw [hlabel, Matrix.mulVec_smul]
  exact scaled_noncollinear u _
    (noncollinear_of_reproductive_branch compact m u v kernelIn extra next D B hm) r hr

end ProducedSections

end Drk.FPL.PairReturnTransversality
