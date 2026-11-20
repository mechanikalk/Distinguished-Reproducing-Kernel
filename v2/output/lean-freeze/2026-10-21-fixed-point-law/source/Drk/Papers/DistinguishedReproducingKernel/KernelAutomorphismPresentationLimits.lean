import Drk.Papers.DistinguishedReproducingKernel.KernelAutomorphismLift

/-!
Finite kernel expansions converging in the norm topology of the SAME RKHS
remain convergent after reindexing their labels by a fixed exact kernel
automorphism, with every coefficient retained. Their limit is the canonical
unitary lift of the original limit. This is a calculated finite-stage law
followed by continuity, not a supplied operator-limit identification.

The statements also cover composition, pairs of marker sections, and scalar
point evaluation. They neither identify the lifted RKHS automorphism with a
finite-dimensional input determinant action nor prove continuity of spatial
jet decoding in a pointwise section topology. Convergence of the original
expansions and invariance of the same complex scalar kernel remain explicit.
-/

noncomputable section
namespace Drk.DRK.KernelAutomorphismPresentationLimits

open Filter Topology KernelAutomorphismLift

variable {X H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Reindexing the labels of every finite expansion, while retaining its
coefficients, converges to the canonical lift of the SAME original limit. -/
-- Review role: MAIN | KernelAutomorphismPresentationLimits.transported_expansions_tendsto
theorem transported_expansions_tendsto (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (l : Filter I) (c : I → X →₀ ℂ) (f : H)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (c j)) l (𝓝 f)) :
    Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H (e x) 1) (c j)) l (𝓝 (lift e hK f)) := by
  simpa only [Function.comp_def, lift_finite_expansion] using
    ((lift e hK).continuous.tendsto f).comp hf

/-- A separately realized limit of these same transported finite stages is
the canonical lift. Nontriviality of the filter is required only for this
uniqueness step, not for the convergence transport itself. -/
-- Review role: MAIN | KernelAutomorphismPresentationLimits.transported_limit_eq
theorem transported_limit_eq (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (l : Filter I) [NeBot l] (c : I → X →₀ ℂ) (f g : H)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (c j)) l (𝓝 f))
    (hg : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H (e x) 1) (c j)) l (𝓝 g)) :
    g = lift e hK f :=
  tendsto_nhds_unique hg (transported_expansions_tendsto e hK l c f hf)

/-- Two successive label transports have their prescribed order on the
same finite coefficients and on the complete limiting section. -/
-- Review role: BRIDGE | KernelAutomorphismPresentationLimits.composed_expansions_tendsto
theorem composed_expansions_tendsto (e q : X ≃ X)
    (he : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (hq : ∀ z w, RKHS.kernel H (q z) (q w) 1 = RKHS.kernel H z w 1)
    (l : Filter I) (c : I → X →₀ ℂ) (f : H)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (c j)) l (𝓝 f)) :
    Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H (e (q x)) 1) (c j)) l
      (𝓝 (lift e he (lift q hq f))) := by
  have h := transported_expansions_tendsto (q.trans e)
    (fun z w => (he (q z) (q w)).trans (hq z w)) l c f hf
  rw [lift_composition e q he hq] at h
  simpa only [Equiv.trans_apply, LinearIsometryEquiv.trans_apply] using h

/-- Two marker expansions can be transported together under the same label
action. This preserves their identity as an ordered pair, without replacing
them by a scalar phase or postulating a finite-dimensional decoded frame. -/
-- Review role: BRIDGE | KernelAutomorphismPresentationLimits.marker_pair_tendsto
theorem marker_pair_tendsto (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (l : Filter I) (c d : I → X →₀ ℂ) (f g : H)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (c j)) l (𝓝 f))
    (hg : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (d j)) l (𝓝 g)) :
    Tendsto (fun j =>
      (Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H (e x) 1) (c j),
       Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H (e x) 1) (d j))) l
      (𝓝 (lift e hK f, lift e hK g)) := by
  exact (transported_expansions_tendsto e hK l c f hf).prodMk_nhds
    (transported_expansions_tendsto e hK l d g hg)

/-- Scalar evaluation is continuous in the RKHS norm topology, so the
transported finite values converge to the calculated inverse-pullback value.
No continuity of section differentiation is used. -/
-- Review role: MAIN | KernelAutomorphismPresentationLimits.transported_evaluation_tendsto
theorem transported_evaluation_tendsto (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (l : Filter I) (c : I → X →₀ ℂ) (f : H)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) (c j)) l (𝓝 f)) (x : X) :
    Tendsto (fun j => (Finsupp.linearCombination ℂ
      (fun w => RKHS.kerFun H (e w) 1) (c j)) x) l (𝓝 (f (e.symm x))) := by
  have h := ((RKHS.continuous_eval x).tendsto (lift e hK f)).comp
    (transported_expansions_tendsto e hK l c f hf)
  simpa only [Function.comp_def, lift_evaluation] using h

end Drk.DRK.KernelAutomorphismPresentationLimits
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
