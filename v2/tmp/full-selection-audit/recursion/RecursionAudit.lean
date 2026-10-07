import Drk.Papers.DistinguishedReproducingKernel.ProducedResponse

noncomputable section
namespace Drk.Audit.Recursion

open Drk.DRK Drk.DRK.RecursiveResponse Filter Topology

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transport cocycle is definitional algebra, not a regularity theorem. -/
theorem transport_cocycle_no_analytic_inputs (P : ClosureProposal Kernel E)
    (s : E) (m n : ℕ) :
    transport P (m + n) s =
      (transport P m (orbit P n s)).comp (transport P n s) := by
  induction m with
  | zero => simp [transport]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [transport]
    rw [ih]
    have ho : orbit P (m + n) s = orbit P m (orbit P n s) :=
      Function.iterate_add_apply P.successor m n s
    rw [ho, ContinuousLinearMap.comp_assoc]

omit [NormedSpace ℝ E] in
/-- A property proved at the base and preserved by actual production is
    available along the entire admitted history. It needs no new all-n input. -/
theorem orbit_property_of_step (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (R : E → Prop) (hstep : ∀ x, D.admitted x → R x → R (P.successor x))
    {s : E} (hs : D.admitted s) (hbase : R s) (n : ℕ) : R (orbit P n s) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    change R ((P.successor)^[n + 1] s)
    rw [Function.iterate_succ_apply']
    exact hstep _ (orbit_admitted P D B hs n) ih

/-- For a verified admitted linear action, an actual admitted curve remains
    differentiable through every return without ambient differentiability.
    The derivative is computed from the same actual orbit. -/
theorem admitted_orbit_curve_of_linear_action (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (T : E →L[ℝ] E)
    (hact : ∀ x, D.admitted x → P.action x = some (P.kernel, T x))
    {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0)
    (hadm : ∀ᶠ t in 𝓝 0, D.admitted (γ t)) (n : ℕ) :
    HasDerivAt (fun t => orbit P n (γ t)) ((T : E → E)^[n] v) 0 := by
  induction n with
  | zero => simpa [orbit] using hγ
  | succ n ih =>
    have hd := T.hasFDerivAt.comp_hasDerivAt 0 ih
    rw [Function.iterate_succ_apply']
    apply hd.congr_of_eventuallyEq
    filter_upwards [hadm] with t ht
    change orbit P (n + 1) (γ t) = T (orbit P n (γ t))
    change (P.successor)^[n + 1] (γ t) = T (orbit P n (γ t))
    rw [Function.iterate_succ_apply']
    exact P.successor_of_output (hact _ (orbit_admitted P D B ht n))

theorem admitted_variation_iterate_of_linear_action (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (T : E →L[ℝ] E)
    (hact : ∀ x, D.admitted x → P.action x = some (P.kernel, T x))
    {s v : E} (hv : AdmittedVariation P D s v) (n : ℕ) :
    AdmittedVariation P D (orbit P n s) ((T : E → E)^[n] v) := by
  obtain ⟨γ, hγ, hd, hadm⟩ := hv
  refine ⟨fun t => orbit P n (γ t), congrArg (orbit P n) hγ,
    admitted_orbit_curve_of_linear_action P D B T hact hd hadm n, ?_⟩
  filter_upwards [hadm] with t ht
  exact orbit_admitted P D B ht n

#print axioms transport_cocycle_no_analytic_inputs
#print axioms orbit_property_of_step
#print axioms admitted_orbit_curve_of_linear_action
#print axioms admitted_variation_iterate_of_linear_action

end Drk.Audit.Recursion
