import Drk.Papers.NoFreeParameters.PresentationContactCoverage

noncomputable section
open Filter Topology Drk.DRK Drk.FPL.PresentationContactCoverage

private abbrev Carrier := Fin 2 → ℝ

-- Finite preimages account for the full carrier, including the transverse axis.
example : Function.Surjective
    ((2 : ℝ) • (LinearMap.id : Carrier →ₗ[ℝ] Carrier) : Carrier →ₗ[ℝ] Carrier) := by
  apply surjective_of_coordinate_probes _ (fun j => Pi.single j (1 / 2))
  intro j
  ext i
  simp [Pi.single_apply]

/-! Regression of the presentation interface only. This finite-prefix example
is not claimed to realize the full geometric reproductive datum. -/
private def proposal : ClosureProposal ℝ Carrier where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1, x)

private def stages : Analytic.Presentations Carrier (ℝ × Carrier) ℕ where
  presentation := fun _ => Bool
  nonempty := fun _ => ⟨false⟩
  value := fun x p j => if p && decide (j = 0) then (1, 0) else (1, x)

private theorem stage_limit (x : Carrier) (p : Bool) :
    Tendsto (stages.value x p) atTop (𝓝 (1, x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  simp [stages, Nat.ne_of_gt hj]

private theorem realizes : Analytic.Realizes stages atTop proposal := by
  intro x output
  constructor
  · intro h
    have he : (1, x) = output := Option.some.inj h
    subst output
    exact stage_limit x
  · intro h
    have he : output = (1, x) := tendsto_nhds_unique (h false) (stage_limit x false)
    subst output
    rfl

-- Coverage follows from finitely many calculated stage values, despite a
-- different allowed finite prefix. It is not inferred from index bijectivity.
example : Function.Surjective (LinearMap.id : Carrier →ₗ[ℝ] Carrier) := by
  apply surjective_of_realized_probes stages atTop proposal realizes id
    (fun x => (1, x)) (fun _ => rfl) Prod.snd continuous_snd
    LinearMap.id (fun _ => rfl) (fun j => Pi.single j 1)
  intro j
  refine ⟨true, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp [stages, Nat.ne_of_gt hk]

#print axioms surjective_of_coordinate_probes
#print axioms surjective_of_realized_probes
#print axioms no_contact_model_of_realized_stages
