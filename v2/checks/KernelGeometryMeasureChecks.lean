import Drk.Papers.NoFreeParameters.KernelGeometryMeasure

/-! Regression checks for the same-state kernel/metric/measure connection.
The first fixture is an evolving reflection with nonconstant density, not
an asserted intrinsic DRK solution. The final check verifies that merely
a constant comparison function cannot determine a nontrivial whole-state metric. -/

noncomputable section
open Drk.DRK Drk.FPL.KernelGeometryCover Drk.FPL.KernelGeometryMeasure MeasureTheory
open scoped ENNReal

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

private def weight (k : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + k)

private theorem measurableWeight : Measurable (fun x : A => weight (K x x)) := by
  unfold weight K
  fun_prop

-- No independently supplied isometry or measure-preservation hypothesis.
example (n : ℕ) : Isometry ((admittedReturn P D B)^[n]) ∧
    MeasurePreserving ((admittedReturn P D B)^[n])
      ((Measure.hausdorffMeasure 1).withDensity (fun x => weight (K x x)))
      ((Measure.hausdorffMeasure 1).withDensity (fun x => weight (K x x))) :=
  admitted_recursive_metric_measure P D B K metricReadout kernelMetric
    kernelReturned 1 weight measurableWeight n

example : weight (K ⟨(1, 0), rfl⟩ ⟨(1, 0), rfl⟩) = 1 ∧
    weight (K ⟨(1, 2), rfl⟩ ⟨(1, 2), rfl⟩) = 5 := by
  norm_num [weight, K]

example : admittedReturn P D B ⟨(1, 2), rfl⟩ = ⟨(1, -2), rfl⟩ := rfl

example : (admittedReturn P D B ⟨(1, 2), rfl⟩).val ≠ (1, 2) := by
  norm_num [admittedReturn, ClosureProposal.successor, P]

-- These are the actual old recursive states, not a newly chosen history.
example (n : ℕ) (s : A) :
    (((admittedReturn P D B)^[n]) s).val = RecursiveResponse.orbit P n s.val :=
  admitted_iterate_val P D B n s

-- A scalar repair is excluded on a transported kernel-derived measure,
-- without adding measure preservation as a hypothesis to the example.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : X → X → ℂ) (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel K readout) (f : X → X)
    (hreturn : ∀ x y, K (f x) (f y) = K x y) (honto : Function.Surjective f)
    (d : ℝ) (ρ : ℂ → ℝ≥0∞) (hw : Measurable (fun x => ρ (K x x)))
    (hK : FixedMeasure.ReproducesWith
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x))) K)
    (hne : ∃ x y, K x y ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hscaled : FixedMeasure.ReproducesWith
      (Measure.map f ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x))))
      (fun x y => c * K x y)) : c = 1 :=
  scale_eq_one_after_measure_transport
    (weighted_measurePreserving_of_exact_kernel K readout hmetric f hreturn honto d ρ hw)
    K hK hne c hc hscaled

example : ¬ ∃ readout : ℝ → ℝ → ℝ → ℝ → ℝ,
    MetricFromKernel (fun (_ _ : ℝ) => (1 : ℝ)) readout := by
  rintro ⟨readout, h⟩
  have hsame := h (0 : ℝ) 0
  have hdistinct := h (0 : ℝ) 1
  norm_num at hsame hdistinct
  linarith

#print axioms measurePreserving_withDensity_of_invariant
#print axioms measurePreserving_of_exact_kernel
#print axioms weighted_measurePreserving_of_exact_kernel
#print axioms admitted_iterate_val
#print axioms admitted_kernel_iterate
#print axioms admitted_recursive_metric_measure
#print axioms maintained_kernel_return
#print axioms state_eq_of_section_eq
#print axioms recursive_maintained_geometry
#print axioms scale_eq_one_after_measure_transport
