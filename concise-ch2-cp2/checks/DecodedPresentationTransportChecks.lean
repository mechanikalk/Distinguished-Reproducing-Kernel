import Drk.Papers.NoFreeParameters.DecodedPresentationTransport

noncomputable section
open Matrix Filter Topology Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport
open Drk.FPL.SectionPresentationTransport Drk.FPL.SectionFrameReconstruction
open Drk.FPL.DecodedPresentationTransport

private def oneSection {n : ℕ} (compact : Bool) (p : ℕ) (w : Vec n) :
    Expansion compact p (kernelSection compact p w) :=
  ⟨Finsupp.single w 1, by simp⟩

-- The complete derivative decoder covers a three-coordinate chart. This is
-- not a one-dimensional scalar contact measurement or a dimension-two fact.
example (compact : Bool) : Function.Surjective
    (fun w : Vec 3 => labelFromSection 4 (kernelSection compact 4 w)) := by
  apply decoded_limit_surjective (atTop : Filter ℕ) compact 4 (by norm_num)
    (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp)
    (fun w _ => oneSection compact 4 w)
  intro w
  simpa only [evaluate_eq_pullback, pullback_section, Matrix.one_mulVec]
    using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => kernelSection compact 4 w) atTop (𝓝 (kernelSection compact 4 w)))

-- Half-radius coordinate probes already span all decoded chart coordinates.
-- The input radius is retained and no all-chart family is required.
example (compact : Bool) : Submodule.span ℂ
    (Set.range (fun i : Fin 3 => labelFromSection 4
      (kernelSection compact 4 ((1 / 2 : ℂ) • (Pi.single i 1 : Vec 3))))) = ⊤ := by
  apply decoded_probe_span_top (atTop : Filter ℕ) compact 4 (by norm_num)
    (1 : Matrix (Fin 3) (Fin 3) ℂ) (by simp) (1 / 2 : ℂ) (by norm_num)
    (fun i _ => oneSection compact 4 ((1 / 2 : ℂ) • (Pi.single i 1 : Vec 3)))
  intro i
  simpa only [evaluate_eq_pullback, pullback_section, Matrix.one_mulVec]
    using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => kernelSection compact 4 ((1 / 2 : ℂ) • (Pi.single i 1 : Vec 3)))
      atTop (𝓝 (kernelSection compact 4 ((1 / 2 : ℂ) • (Pi.single i 1 : Vec 3)))))

-- In the same chart, using all scalar multiples of just one anchor still
-- supplies only its line, despite using the full spatial decoder.
example (compact : Bool) (u : Vec 3) :
    Set.range (fun c : ℂ => labelFromSection 4 (kernelSection compact 4 (c • u))) =
      (Submodule.span ℂ {u} : Set (Vec 3)) := by
  simpa only [Matrix.one_mulVec] using
    (decoded_axial_range (atTop : Filter ℕ) compact 4 (by norm_num)
      (1 : Matrix (Fin 3) (Fin 3) ℂ) u
      (fun c _ => oneSection compact 4 (c • u))
      (fun c => kernelSection compact 4 (c • u)) (fun c => by
        simpa only [evaluate_eq_pullback, pullback_section, Matrix.one_mulVec]
          using (tendsto_const_nhds : Tendsto
            (fun _ : ℕ => kernelSection compact 4 (c • u)) atTop
            (𝓝 (kernelSection compact 4 (c • u))))))

example (compact : Bool) : ¬ Function.Surjective
    (fun c : ℂ => labelFromSection 4
      (kernelSection compact 4 (c • (Pi.single 0 1 : Vec 3)))) := by
  intro h
  obtain ⟨c, hc⟩ := h (Pi.single 1 1)
  change labelFromSection 4 (kernelSection compact 4
    (c • (Pi.single 0 1 : Vec 3))) = Pi.single 1 1 at hc
  rw [labelFromSection_kernelSection compact 4 (by norm_num)] at hc
  have hy := congrArg (fun v : Vec 3 => v 1) hc
  simp at hy

#print axioms decoded_limit_range
#print axioms decoded_limit_surjective
#print axioms decoded_probe_span_top
#print axioms decoded_axial_range
#print axioms realized_decoder_surjective
