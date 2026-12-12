import Drk.Papers.DistinguishedReproducingKernel.PresentationSectionExtension

/-!
Presentation-limit checks. The stages may carry a vanishing error and need not
preserve the Gram matrix individually. The actual limit must preserve the
same kernel before it acquires the existing isometric dense-span extension.
These are operator reconstruction checks, not universal DRK selection claims.
-/

noncomputable section
open Filter Topology
open Drk.DRK.PresentationSectionExtension Drk.DRK.KernelSectionExtension

section PerturbedStages

variable {X H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    {l : Filter I} [NeBot l]

-- A decaying error is allowed at every stage. No stagewise Gram condition or
-- linearity premise on the actual limit readout R occurs.
example (ψ noise : X → H) (ε : I → ℂ)
    (hε : Tendsto ε l (𝓝 0)) (hgram : GramPreserving ψ)
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ
      (fun x => ψ x + ε i • noise x) c) l (𝓝 (R c)))
    (c : X →₀ ℂ) :
    operator ψ (Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c) =
      R c ∧ ‖R c‖ =
        ‖Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c‖ := by
  have hstage : ∀ x, Tendsto (fun i => ψ x + ε i • noise x) l (𝓝 (ψ x)) := by
    intro x
    simpa using tendsto_const_nhds.add (hε.smul_const (noise x))
  exact ⟨operator_finite_readout hstage R hR hgram c,
    finite_readout_norm hstage R hR hgram c⟩

-- An input linear relation has exactly zero produced content, even when the
-- arbitrary coefficient readout has not been bundled as any kind of map.
example {stage : I → X → H} {ψ : X → H}
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c)))
    (hgram : GramPreserving ψ) (c d : X →₀ ℂ)
    (hcd : Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c =
      Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) d) :
    R (c - d) = 0 := by
  have hzero := finite_readout_congr hstage R hR hgram
    (c := c - d) (d := 0) (by simp [map_sub, hcd])
  rw [finite_readout_eq hstage R hR] at hzero ⊢
  simpa using hzero

end PerturbedStages

#print axioms linearCombination_tendsto
#print axioms finite_readout_eq
#print axioms actual_readout_eq_of_realizes
#print axioms finite_readout_add_smul
#print axioms operator_finite_readout
#print axioms finite_readout_norm
#print axioms finite_readout_congr
#print axioms operator_unique_of_finite_readout
