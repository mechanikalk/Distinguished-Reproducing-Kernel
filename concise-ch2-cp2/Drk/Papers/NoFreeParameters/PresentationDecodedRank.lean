import Drk.Papers.NoFreeParameters.SectionPresentationTransport
import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Calculate the spatial decoder of the actual finite section evaluation rule.
Every allowed expansion of k_w evaluates to k_(F w). Pointwise limit
uniqueness identifies the complete produced section before taking spatial
first derivatives; no differentiation through a limit is used.

For the symmetric axial packet, all output labels are c_i F u. Even an
invertible F preserves this one-dimensional label span. Selecting source
AND next-output columns instead gives a span contained in {u,F u}, of rank
at most two. That selected frame is singular when ambient n>2. This is not
by itself a kernel defect or a proof that the full DRK datum forbids n>2:
the construction must still require/supply the nondegenerate readout.

An isometric RKHS extension does not create spatial label independence.
This audit keeps geometric label rank separate from Hilbert section rank,
keeps all indexed content under one common F, and leaves ClosureProposal
unchanged. Further recursive events can add F^2 u, F^3 u, etc.; this two-event
bound does not assert exhaustion of that whole history without its own
calculated recurrence identity. Both signed kernels are covered.
-/

noncomputable section
namespace Drk.FPL.PresentationDecodedRank

section Evaluation
open Matrix Filter Topology KernelJetCarrier KernelSectionTransport
open SectionPresentationTransport

variable {n : ℕ}

/-- Every allowed finite expansion gives the same decoded transported label. -/
-- Review role: BRIDGE | PresentationDecodedRank.label_of_evaluated_section
theorem label_of_evaluated_section (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (e : Expansion compact p (kernelSection compact p w)) :
    SectionFrameReconstruction.labelFromSection p
      (evaluate compact p F (kernelSection compact p w) e) = F.mulVec w := by
  rw [evaluate_eq_pullback]
  exact SectionFrameReconstruction.labelFromSection_pullback compact p hp F w

/-- No differentiation through a limit is needed. Exact finite evaluation first
identifies the entire limit section, whose label is then decoded. -/
-- Review role: BRIDGE | PresentationDecodedRank.label_of_evaluation_limit
theorem label_of_evaluation_limit {I : Type*} (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (e : I → Expansion compact p (kernelSection compact p w))
    (f : (Fin n → ℂ) → ℂ)
    (hlim : Tendsto (fun j => evaluate compact p F (kernelSection compact p w) (e j))
      l (𝓝 f)) :
    SectionFrameReconstruction.labelFromSection p f = F.mulVec w := by
  have heval : (fun j => evaluate compact p F (kernelSection compact p w) (e j)) =
      (fun _ : I => kernelSection compact p (F.mulVec w)) := by
    funext j
    rw [evaluate_eq_pullback, pullback_section]
  rw [heval] at hlim
  have hf : f = kernelSection compact p (F.mulVec w) :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  rw [hf]
  exact SectionFrameReconstruction.labelFromSection_kernelSection compact p hp _

/-- One common full-rank F cannot turn collinear labels into independent labels.
This exact identity does not even need full rank or unitarity of F. -/
-- Review role: BRIDGE | PresentationDecodedRank.evaluated_axial_labels
theorem evaluated_axial_labels {Index : Type*}
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) (c : Index → ℂ)
    (e : (i : Index) → Expansion compact p (kernelSection compact p (c i • u)))
    (i : Index) :
    SectionFrameReconstruction.labelFromSection p
      (evaluate compact p F (kernelSection compact p (c i • u)) (e i)) =
        c i • F.mulVec u := by
  rw [label_of_evaluated_section compact p hp, Matrix.mulVec_smul]

/-- Therefore a simultaneous output-only n-column frame decoded from an axial
packet is degenerate for n≥2, including n=2. This does not concern the verified
frame built from two consecutive events, whose two anchors can differ. -/
-- Review role: BRIDGE | PresentationDecodedRank.evaluated_axial_frame_det_zero
theorem evaluated_axial_frame_det_zero (hn : 2 ≤ n)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) (c : Fin n → ℂ)
    (e : (i : Fin n) → Expansion compact p (kernelSection compact p (c i • u))) :
    (SectionFrameReconstruction.frameFromSections p
      (fun i => evaluate compact p F (kernelSection compact p (c i • u)) (e i))).det = 0 := by
  apply SectionFrameReconstruction.axial_sections_frame_determinant_zero
    hn compact p hp (F.mulVec u) c
  intro i
  rw [evaluate_eq_pullback, pullback_section, Matrix.mulVec_smul]


/-- Connect the spatial decoder to an ACTUAL output of the same realized
presentation rule. The finite stage formula is an explicit calculation
obligation, not inferred from Realizes. Only the section readout is continuous;
the derivative decoder is applied after identifying the limit function. -/
-- Review role: BRIDGE | PresentationDecodedRank.label_of_realized_output
theorem label_of_realized_output {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]
    (A : DRK.Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l] (P : DRK.ClosureProposal Kernel State)
    (hreal : DRK.Analytic.Realizes A l P) {s : State} {output : Kernel × State}
    (hout : P.action s = some output)
    (readout : Kernel × State → ((Fin n → ℂ) → ℂ)) (hreadout : Continuous readout)
    (q : A.presentation s) (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ)
    (e : I → Expansion compact p (kernelSection compact p w))
    (hcalc : ∀ᶠ j in l, readout (A.value s q j) =
      evaluate compact p F (kernelSection compact p w) (e j)) :
    SectionFrameReconstruction.labelFromSection p (readout output) = F.mulVec w := by
  have hlim := (hreadout.tendsto output).comp ((hreal s output).mp hout q)
  exact label_of_evaluation_limit l compact p hp F w e (readout output)
    (hlim.congr' hcalc)


end Evaluation

section Rank
open Matrix KernelJetCarrier SectionFrameReconstruction
open SectionPresentationTransport

/-- Columns generated from two geometric labels have rank at most two,
regardless of the rank of the operator that relates the two labels. -/
-- Review role: SUPPORT | PresentationDecodedRank.pair_generated_rank_le_two
theorem pair_generated_rank_le_two {n : ℕ} (u v α β : Fin n → ℂ) :
    Matrix.rank (fun (row col : Fin n) => α col * u row + β col * v row) ≤ 2 := by
  classical
  let L : Matrix (Fin n) (Fin 2) ℂ := fun row j => if j = 0 then u row else v row
  let R : Matrix (Fin 2) (Fin n) ℂ := fun j col => if j = 0 then α col else β col
  have hfactor : (fun (row col : Fin n) => α col * u row + β col * v row) = L * R := by
    ext row col
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hfactor]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)

/-- In ambient dimension greater than two, no square frame built from only
the entering anchor and its produced image has nonzero determinant. This
bounds the selected content rank, not the ambient dimension by itself. -/
-- Review role: SUPPORT | PresentationDecodedRank.pair_generated_det_zero
theorem pair_generated_det_zero {n : ℕ} (hn : 2 < n) (u v α β : Fin n → ℂ) :
    Matrix.det (fun (row col : Fin n) => α col * u row + β col * v row) = 0 := by
  classical
  by_contra hdet
  let B : Matrix (Fin n) (Fin n) ℂ :=
    fun row col => α col * u row + β col * v row
  have hunit : IsUnit B :=
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrank : B.rank = n := by
    simpa using Matrix.rank_of_isUnit B hunit
  have hle : B.rank ≤ 2 := pair_generated_rank_le_two u v α β
  omega

/-- The same rank obstruction holds for the actual spatial first-jet decoder
once its selected consecutive sections are identified with these labels. -/
-- Review role: BRIDGE | PresentationDecodedRank.consecutive_decoded_det_zero
theorem consecutive_decoded_det_zero {n : ℕ} (hn : 2 < n)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (u α β : Fin n → ℂ)
    (f : Fin n → Section n)
    (hsections : ∀ j, f j = kernelSection compact p (α j • u + β j • F.mulVec u)) :
    (frameFromSections p f).det = 0 := by
  rw [frameFromSections_labels compact p hp f
    (fun j => α j • u + β j • F.mulVec u) hsections]
  exact pair_generated_det_zero hn u (F.mulVec u) α β


/-- Select any n columns from an axial input and its evaluated output. Their
labels are calculated, not supplied by a frame-reconstruction hypothesis.
The conclusion concerns this consecutive-event readout only; it is not a
kernel defect or an independent proof of a bound on ambient dimension. -/
-- Review role: BRIDGE | PresentationDecodedRank.evaluated_consecutive_frame_det_zero
theorem evaluated_consecutive_frame_det_zero {n : ℕ} (hn : 2 < n)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (u c : Fin n → ℂ)
    (useSource : Fin n → Bool)
    (e : (i : Fin n) → Expansion compact p (kernelSection compact p (c i • u))) :
    (SectionFrameReconstruction.frameFromSections p (fun j =>
      if useSource j then kernelSection compact p (c j • u)
      else evaluate compact p F (kernelSection compact p (c j • u)) (e j))).det = 0 := by
  apply consecutive_decoded_det_zero hn compact p hp F u
    (fun j => if useSource j then c j else 0)
    (fun j => if useSource j then 0 else c j)
  intro j
  cases useSource j with
  | false =>
      simp [evaluate_eq_pullback, KernelSectionTransport.pullback_section, Matrix.mulVec_smul]
  | true => simp


end Rank

end Drk.FPL.PresentationDecodedRank
