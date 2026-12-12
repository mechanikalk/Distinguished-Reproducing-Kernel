import Drk.Papers.NoFreeParameters.PresentationDecodedRank

/-!
Positive coverage results for the full spatial section decoder. The decoder
L_p has one complex component per chart coordinate; it is not the single
real scalar contact readout. The evaluated section limits are identified as
functions before decoding, using the existing pointwise-limit theorem.

All coverage conclusions refer to this SAME complex coordinate chart and
the specified family of evaluated kernel sections. The all-label statements
do not assert that every formal chart label is admitted in a noncompact
RKHS. The finite-probe result permits any nonzero probe radius, retaining
the radius in the calculation. Axial probes cover only their transported
line. None of these results identifies this chart with a hypothetical H/O
horizontal carrier or supplies its required symmetry lifts.
-/

noncomputable section
namespace Drk.FPL.DecodedPresentationTransport

open Matrix Filter Topology KernelJetCarrier SectionPresentationTransport
open SectionFrameReconstruction PresentationDecodedRank

variable {n : ℕ} {I : Type*}

/-- The full decoder of the calculated limit family has exactly the image
of the same finite matrix F. No continuity of the derivative decoder is used. -/
-- Review role: BRIDGE | DecodedPresentationTransport.decoded_limit_range
theorem decoded_limit_range (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ)
    (e : (w : Vec n) → I → Expansion compact p (kernelSection compact p w))
    (f : Vec n → Section n)
    (hlim : ∀ w, Tendsto
      (fun j => evaluate compact p F (kernelSection compact p w) (e w j)) l (𝓝 (f w))) :
    Set.range (fun w => labelFromSection p (f w)) = Set.range F.mulVec := by
  congr 1
  funext w
  exact label_of_evaluation_limit l compact p hp F w (e w) (f w) (hlim w)

/-- A unitary F makes the full decoder onto its own complex chart when the
evaluated limit family is supplied for every label of that chart. -/
-- Review role: BRIDGE | DecodedPresentationTransport.decoded_limit_surjective
theorem decoded_limit_surjective (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.conjTranspose * F = 1)
    (e : (w : Vec n) → I → Expansion compact p (kernelSection compact p w))
    (f : Vec n → Section n)
    (hlim : ∀ w, Tendsto
      (fun j => evaluate compact p F (kernelSection compact p w) (e w j)) l (𝓝 (f w))) :
    Function.Surjective (fun w => labelFromSection p (f w)) := by
  intro z
  refine ⟨F.conjTranspose.mulVec z, ?_⟩
  change labelFromSection p (f (F.conjTranspose.mulVec z)) = z
  rw [label_of_evaluation_limit l compact p hp F _ (e _) (f _) (hlim _),
    Matrix.mulVec_mulVec, mul_eq_one_comm.mp hF, Matrix.one_mulVec]

/-- Only n coordinate probes at any nonzero radius are needed to span the
same chart. The theorem retains their radius and needs no all-label family. -/
-- Review role: MAIN | DecodedPresentationTransport.decoded_probe_span_top
theorem decoded_probe_span_top (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.conjTranspose * F = 1)
    (r : ℂ) (hr : r ≠ 0)
    (e : (i : Fin n) → I → Expansion compact p
      (kernelSection compact p (r • (Pi.single i 1 : Vec n))))
    (f : Fin n → Section n)
    (hlim : ∀ i, Tendsto (fun j => evaluate compact p F
      (kernelSection compact p (r • (Pi.single i 1 : Vec n))) (e i j)) l (𝓝 (f i))) :
    Submodule.span ℂ (Set.range (fun i => labelFromSection p (f i))) = ⊤ := by
  have hlabels : (fun i => labelFromSection p (f i)) = (r • F).col := by
    funext i
    rw [label_of_evaluation_limit l compact p hp F _ (e i) (f i) (hlim i),
      Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rfl
  rw [hlabels, ← Matrix.range_toLin']
  apply LinearMap.range_eq_top.mpr
  intro z
  refine ⟨r⁻¹ • F.conjTranspose.mulVec z, ?_⟩
  change (r • F).mulVec (r⁻¹ • F.conjTranspose.mulVec z) = z
  calc
    _ = r • F.mulVec (r⁻¹ • F.conjTranspose.mulVec z) := Matrix.smul_mulVec r F _
    _ = z := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hF,
        Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- Restricting the same evaluated family to axial labels gives exactly the
transported complex line, rather than coverage of the whole spatial chart. -/
-- Review role: BRIDGE | DecodedPresentationTransport.decoded_axial_range
theorem decoded_axial_range (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (u : Vec n)
    (e : (c : ℂ) → I → Expansion compact p (kernelSection compact p (c • u)))
    (f : ℂ → Section n)
    (hlim : ∀ c, Tendsto
      (fun j => evaluate compact p F (kernelSection compact p (c • u)) (e c j))
      l (𝓝 (f c))) :
    Set.range (fun c => labelFromSection p (f c)) =
      (Submodule.span ℂ {F.mulVec u} : Set (Vec n)) := by
  have hlabels (c : ℂ) : labelFromSection p (f c) = c • F.mulVec u := by
    rw [label_of_evaluation_limit l compact p hp F _ (e c) (f c) (hlim c),
      Matrix.mulVec_smul]
  ext z
  change (∃ c, labelFromSection p (f c) = z) ↔ z ∈ Submodule.span ℂ {F.mulVec u}
  rw [Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by simpa only [hlabels] using hc⟩

/-- Actual realized output sections supply the full decoder coverage when
the same evaluated finite formula has been calculated at every source label.
Continuity is required of the section readout, never of L_p. -/
-- Review role: MAIN | DecodedPresentationTransport.realized_decoder_surjective
theorem realized_decoder_surjective {K S : Type*} [Zero K]
    [TopologicalSpace (K × S)]
    (A : DRK.Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : DRK.ClosureProposal K S) (hreal : DRK.Analytic.Realizes A l P)
    (source : Vec n → S) (output : Vec n → K × S)
    (hout : ∀ w, P.action (source w) = some (output w))
    (readout : K × S → Section n) (hreadout : Continuous readout)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.conjTranspose * F = 1)
    (e : (w : Vec n) → I → Expansion compact p (kernelSection compact p w))
    (hcalc : ∀ w, ∃ q : A.presentation (source w), ∀ᶠ j in l,
      readout (A.value (source w) q j) =
        evaluate compact p F (kernelSection compact p w) (e w j)) :
    Function.Surjective (fun w => labelFromSection p (readout (output w))) := by
  apply decoded_limit_surjective l compact p hp F hF e
    (fun w => readout (output w))
  intro w
  obtain ⟨q, hq⟩ := hcalc w
  exact ((hreadout.tendsto (output w)).comp
    ((hreal (source w) (output w)).mp (hout w) q)).congr' hq

end Drk.FPL.DecodedPresentationTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
