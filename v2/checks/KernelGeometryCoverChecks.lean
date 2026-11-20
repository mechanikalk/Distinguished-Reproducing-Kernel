import Drk.Papers.NoFreeParameters.KernelGeometryCover

/-! A non-identity return on a proper admitted slice of a larger state space.
The slice is not open in the ambient plane. Predecessors supply surjectivity;
the fixed, nonconstant linear kernel supplies its metric. This is a test of
the covering connector, not a claim that this toy branch selects CH2. -/

noncomputable section
open Drk.DRK Drk.FPL.KernelGeometryCover

private def P : ClosureProposal ℝ (ℝ × ℝ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun k s => s.1 = k
  action := fun s => some (1, (1, -s.2))

private def D : P.AdmittedDomain where
  admitted := fun s => s.1 = 1
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun h => h
  prior := by
    intro s hs
    refine ⟨(1, -s.2), rfl, ?_⟩
    change some (1, (1, - -s.2)) = some (1, s)
    rw [neg_neg]
    exact congrArg (fun x : ℝ × ℝ => some ((1 : ℝ), x)) (Prod.ext hs.symm rfl)

private theorem B : D.ReproductiveBranch := by
  refine ⟨⟨(1, 0), rfl⟩, ?_⟩
  intro s hs
  exact ⟨(1, -s.2), hs, rfl, rfl⟩

private abbrev A := {s : ℝ × ℝ // D.admitted s}

private def K (s t : A) : ℝ := s.val.2 * t.val.2

private def metricReadout (aa bb _cc dd : ℝ) : ℝ := Real.sqrt (aa + dd - 2 * bb)

private theorem kernelMetric : MetricFromKernel K metricReadout := by
  intro s t
  have hs : s.val.1 = 1 := s.property
  have ht : t.val.1 = 1 := t.property
  change max (dist s.val.1 t.val.1) (dist s.val.2 t.val.2) =
    Real.sqrt (s.val.2 * s.val.2 + t.val.2 * t.val.2 - 2 * (s.val.2 * t.val.2))
  rw [hs, ht, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  have he : s.val.2 * s.val.2 + t.val.2 * t.val.2 - 2 * (s.val.2 * t.val.2) =
      (s.val.2 - t.val.2)^2 := by ring
  rw [he, Real.sqrt_sq_eq_abs]

private theorem kernelReturned (s t : A) :
    K (admittedReturn P D B s) (admittedReturn P D B t) = K s t := by
  change (-s.val.2) * (-t.val.2) = s.val.2 * t.val.2
  ring

-- No openness, completeness, surjectivity, covering, or C7 input is used.
example : IsCoveringMap (admittedReturn P D B) ∧
    Function.Surjective (admittedReturn P D B) :=
  admitted_covering_of_exact_kernel P D B K metricReadout kernelMetric kernelReturned

-- Confirm the action actually moves content while keeping the carried K.
example : admittedReturn P D B ⟨(1, 2), rfl⟩ = ⟨(1, -2), rfl⟩ := rfl

example (n : ℕ) : IsCoveringMap ((admittedReturn P D B)^[n]) := by
  apply covering_iterates_of_surjective_isometry
  · exact isometry_of_exact_kernel K K metricReadout kernelMetric kernelMetric
      (admittedReturn P D B) kernelReturned
  · exact admittedReturn_surjective P D B

#print axioms covering_of_surjective_isometry
#print axioms covering_iterates_of_surjective_isometry
#print axioms covering_of_complete_isometry
#print axioms surjective_of_complete_isometry
#print axioms completeCopyHomeomorph
#print axioms isometry_of_exact_kernel
#print axioms kernel_nonconstant_of_metric
#print axioms covering_of_exact_kernel
#print axioms surjective_covering_of_exact_kernel
#print axioms point_kernel_return_of_scalar_conclusions
#print axioms point_covering_of_scalar_conclusions
#print axioms admittedReturn_surjective
#print axioms admitted_covering_of_exact_kernel
#print axioms admitted_covering_of_scalar_conclusions
#print axioms admitted_covering_of_maintained_kernel
#print axioms admitted_recursive_covering_of_scalar_conclusions
#print axioms CH2Ball_simplyConnected
#print axioms CH2_surjective_covering_with_readout
#print axioms CH2_surjective_covering
#print axioms CH2_global_homeomorph
