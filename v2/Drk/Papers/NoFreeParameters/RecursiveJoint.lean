-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.MetricReturn
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse

/-!
An optional sufficient criterion connecting the joint scalar theorem to
recursive admissibility. Future detection is NOT a requirement of DRK, and
off-channel content retained in Σ′ need not fail any later reproduction.
Do not instantiate the horizontal response with the entire state chart
without a justified boundary identification. Complete horizontal
cyclic exhaustion follows when each off-channel direction would violate a later
return of the SAME produced history. This replaces the previous one-step
increment-containment route; it does not assert that future detection has
already been calculated from the intrinsic DRK construction. Under the other
premises, future detection is equivalent to cyclicity itself; the explicit
equivalence below audits this sufficient route, not a mandatory datum premise.
-/

noncomputable section
namespace Drk.FPL.RecursiveJoint

open Filter Topology
open DRK DRK.WholeStateResponse DRK.RecursiveResponse
open QuadraticReturn MetricReturn

variable {A H F Kernel G : Type*}
    [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Module A H] [IsScalarTower ℝ A H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Zero Kernel]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ A] in
/-- The generated horizontal channel exhausts all admitted horizontal
variations if every direction outside it would break a subsequent return.
No separate cyclicity, horizontal rank, or one-step image bound is assumed. -/
-- Review role: ALTERNATIVE | RecursiveJoint.cyclicity_of_recursive_constraints
theorem cyclicity_of_recursive_constraints (P : ClosureProposal Kernel F)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    {g : F → G} {c : G} (C : F → F →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    (s : F) (ι : H →ₗᵢ[ℝ] F) (u : H)
    (hvariations : ∀ v : H, AdmittedVariation P D s (ι v))
    (hdetect : ∀ v : H, (¬ ∃ a : A, a • u = v) →
      ∃ n, C (orbit P n s) (transport P n s (ι v)) ≠ 0) :
    ∀ v : H, ∃ a : A, a • u = v := by
  let L := (channel (A := A) u).map ι.toLinearMap
  have hLV : L ≤ ι.toLinearMap.range := by
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  have hexhaust := exhaustion_of_recursive_constraints P D B hdiff C hlevel hg
    s ι.toLinearMap.range L hLV (by
      rintro _ ⟨v, rfl⟩
      exact hvariations v) (by
      rintro _ ⟨v, rfl⟩ hnot
      apply hdetect v
      intro hv
      exact hnot ⟨v, hv, rfl⟩)
  intro v
  have hv : ι v ∈ L := by rw [← hexhaust]; exact ⟨v, rfl⟩
  obtain ⟨w, ⟨a, ha⟩, hw⟩ := hv
  exact ⟨a, ha.trans (ι.injective hw)⟩

omit [FiniteDimensional ℝ A] in
/-- Audit the remaining premise. Every admitted variation already obeys every
recursive constraint. Detecting all off-channel admitted variations is thus
equivalent to there being none. Only an independently verified construction
calculation can discharge this premise. -/
-- Review role: ALTERNATIVE | RecursiveJoint.recursive_detection_iff_cyclicity
theorem recursive_detection_iff_cyclicity (P : ClosureProposal Kernel F)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    {g : F → G} {c : G} (C : F → F →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    (s : F) (ι : H →ₗᵢ[ℝ] F) (u : H)
    (hvariations : ∀ v : H, AdmittedVariation P D s (ι v)) :
    (∀ v : H, (¬ ∃ a : A, a • u = v) →
      ∃ n, C (orbit P n s) (transport P n s (ι v)) ≠ 0) ↔
      ∀ v : H, ∃ a : A, a • u = v := by
  constructor
  · exact cyclicity_of_recursive_constraints P D B hdiff C hlevel hg s ι u hvariations
  · intro h v hnot
    exact (hnot (h v)).elim

/-- The previous joint scalar/Euler results with exhaustion now supplied by
recursive admissibility. The verified constraint C can be the coupled
horizontal/real-phase return derivative from `recursive_balance`.
Quadratic generation, the metric scalar flow, nonzero response and future
separation still require their intrinsic construction; no full-datum necessity
claim is introduced by this theorem. -/
-- Review role: ALTERNATIVE | RecursiveJoint.joint_consequences_of_recursion
theorem joint_consequences_of_recursion [Nontrivial A] [CompleteSpace A]
    (P : ClosureProposal Kernel F) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    {g : F → G} {c : G} (C : F → F →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    (s : F) (ι : H →ₗᵢ[ℝ] F) (Q : A) (u : H)
    (hdim : Module.finrank ℝ A = 2) (hgen : Algebra.adjoin ℝ {Q} = ⊤)
    (hscalar : ∀ v : H, ∀ᶠ t : ℝ in 𝓝 0,
      ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖)
    (hresponse : Q • u ≠ 0)
    (hvariations : ∀ v : H, AdmittedVariation P D s (ι v))
    (hdetect : ∀ v : H, (¬ ∃ a : A, a • u = v) →
      ∃ n, C (orbit P n s) (transport P n s (ι v)) ≠ 0) : Conclusions Q u := by
  have hcyclic := cyclicity_of_recursive_constraints P D B hdiff C hlevel hg
    s ι u hvariations hdetect
  have hu : u ≠ 0 := by intro h; exact hresponse (by simp [h])
  obtain ⟨w, hw, e, he⟩ := complex_classification_of_metric Q hdim hgen hscalar u hresponse
  exact ⟨hcyclic, w, hw, e, he, generator_square Q e he,
    normalized_square Q hw e he, half_return Q hw e he, normalized_half_return Q hw e he,
    full_return Q hw e he, fun _ ht hr => least_positive_return Q hw e he ht hr,
    cyclic_complex_dimension e u hu hcyclic⟩

end Drk.FPL.RecursiveJoint
