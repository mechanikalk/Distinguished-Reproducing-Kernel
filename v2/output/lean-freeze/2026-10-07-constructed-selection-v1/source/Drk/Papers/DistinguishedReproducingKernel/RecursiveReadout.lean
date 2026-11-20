import Drk.Papers.DistinguishedReproducingKernel.History
import Drk.Papers.DistinguishedReproducingKernel.ReturnBalance

/-!
Every fixed readout of the actual returned kernel is locally constant along
an eventually admitted family, at every future reproduction. This uses the
existing action, kernel component, and successor iteration throughout.

No regularity of the readout, input family, or whole-state successor is
required: exact return supplies the local constant function before calculus.
The normed additive structures on Kernel and State are inherited from the
existing `ReturnBalance.kernelReturn` API; neither needs an ℝ-module structure.
-/

noncomputable section
namespace Drk.DRK.RecursiveReadout

open Filter Topology RecursiveResponse ReturnBalance

variable {Kernel State : Type*}
    [NormedAddCommGroup Kernel] [NormedAddCommGroup State]

/-- A fixed readout sees the same maintained kernel at any actual future event.
The whole successor is allowed to evolve. -/
-- Review role: BRIDGE | RecursiveReadout.orbit_kernel_readout_eq
theorem orbit_kernel_readout_eq {Value : Type*}
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (readout : Kernel → Value)
    {s : State} (hs : D.admitted s) (j : ℕ) :
    readout (kernelReturn P (orbit P j s)) = readout P.kernel := by
  rw [kernelReturn_of_output P (orbit_output P D B hs j)]

/-- Eventual admission of the input family supplies local constancy at every
future event. No admitted neighborhood in the whole state space is used. -/
-- Review role: BRIDGE | RecursiveReadout.eventually_orbit_kernel_readout_eq
theorem eventually_orbit_kernel_readout_eq {Value : Type*}
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (readout : Kernel → Value)
    (γ : ℝ → State) {t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀, D.admitted (γ t)) (j : ℕ) :
    (fun t => readout (kernelReturn P (orbit P j (γ t)))) =ᶠ[𝓝 t₀]
      (fun _ => readout P.kernel) := by
  filter_upwards [hadm] with t ht
  exact orbit_kernel_readout_eq P D B readout ht j

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative is proved to exist and to be zero. It is not the default
value of `deriv` at a function whose differentiability is unknown. -/
-- Review role: BRIDGE | RecursiveReadout.orbit_kernel_readout_hasDerivAt_zero
theorem orbit_kernel_readout_hasDerivAt_zero
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (readout : Kernel → F)
    (γ : ℝ → State) {t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀, D.admitted (γ t)) (j : ℕ) :
    HasDerivAt (fun t => readout (kernelReturn P (orbit P j (γ t)))) 0 t₀ :=
  (hasDerivAt_const t₀ (readout P.kernel)).congr_of_eventuallyEq
    (eventually_orbit_kernel_readout_eq P D B readout γ hadm j)

/-- Any independently calculated derivative of this same readout must vanish. -/
-- Review role: BRIDGE | RecursiveReadout.orbit_kernel_readout_derivative_eq_zero
theorem orbit_kernel_readout_derivative_eq_zero
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (readout : Kernel → F)
    (γ : ℝ → State) {t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀, D.admitted (γ t)) (j : ℕ) {d : F}
    (hd : HasDerivAt (fun t => readout (kernelReturn P (orbit P j (γ t)))) d t₀) :
    d = 0 :=
  hd.unique (orbit_kernel_readout_hasDerivAt_zero P D B readout γ hadm j)

/-- A nonzero derivative of the actual future returned-kernel readout rules
out eventual admission of the original family. This requires no matrix model,
period, state differentiability, or separately supplied level-set equation. -/
-- Review role: BRIDGE | RecursiveReadout.nonzero_orbit_kernel_readout_derivative_excludes_admission
theorem nonzero_orbit_kernel_readout_derivative_excludes_admission
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (readout : Kernel → F)
    (γ : ℝ → State) (j : ℕ) {t₀ : ℝ} {d : F}
    (hd : HasDerivAt (fun t => readout (kernelReturn P (orbit P j (γ t)))) d t₀)
    (hne : d ≠ 0) : ¬ ∀ᶠ t in 𝓝 t₀, D.admitted (γ t) := by
  intro hadm
  exact hne (orbit_kernel_readout_derivative_eq_zero P D B readout γ hadm j hd)

end Drk.DRK.RecursiveReadout
