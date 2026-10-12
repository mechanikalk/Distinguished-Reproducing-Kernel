import Drk.Papers.NoFreeParameters.QuaternionicKernelJetPositivity

/-!
Finite propagation of a compact-line comparison through the already defined
quaternionic right-unit action. For each of the seven interior probes, an
explicit unit makes that first probe real. The transported pair therefore
commutes, and the product q * conjugate(r) is unchanged. Cubic agreement only
on commuting interior pairs then determines all 49 real Gram entries.

The same real Hilbert positivity test excludes these two requirements together.
The local version transfers only a commuting-line scalar second jet with
a little-o remainder and obtains the necessary coefficient bound a₂ ≤ 0.
The line comparison and the right-unit invariance of the ACTUAL real pairing
are explicit hypotheses. Neither is inferred here from the full DRK datum,
from metric invariance alone, or from an assumed complex two-dimensional slice.
-/

noncomputable section
namespace Drk.FPL.QuaternionicLineRestriction

open Quaternion QuaternionicGeneratorContraction QuaternionicCubicPositivity
open scoped InnerProductSpace

local notation "ℍ" => Quaternion ℝ

/-- A finite choice of units, one for each first probe. Its right action sends
that probe to the nonnegative real axis. -/
-- Review role: SUPPORT | QuaternionicLineRestriction.aligner
def aligner : Fin 7 → ℍ := ![1, iUnit, -iUnit, jUnit, -jUnit, kUnit, -kUnit]

-- Review role: BRIDGE | QuaternionicLineRestriction.aligner_normSq
theorem aligner_normSq (a : Fin 7) : normSq (aligner a) = 1 := by
  fin_cases a <;> norm_num [aligner, iUnit, jUnit, kUnit, Quaternion.normSq_def']

/-- This is exactly the existing boundary right-unit transport in one
quaternionic coordinate, not a new action on the probes. -/
-- Review role: BRIDGE | QuaternionicLineRestriction.actual_right_action
theorem actual_right_action (a : Fin 7) (q : ℍ) :
    QuaternionicBoundaryObstruction.horizontalAction 1 (aligner a) (aligner_normSq a)
      (fun _ => q) 0 = q * star (aligner a) := rfl

-- Review role: BRIDGE | QuaternionicLineRestriction.aligned_probe_real
theorem aligned_probe_real (a : Fin 7) :
    probe a * star (aligner a) = ((if a = 0 then 0 else 1 / 2 : ℝ) : ℍ) := by
  fin_cases a <;> apply Quaternion.ext <;>
    norm_num [probe, aligner, iUnit, jUnit, kUnit, Quaternion.inv_def, Quaternion.normSq_def']

/-- Each of the 49 transformed pairs lies in a commuting subalgebra, since
its first entry is real. No global transitivity theorem is used. -/
-- Review role: BRIDGE | QuaternionicLineRestriction.aligned_pair_commute
theorem aligned_pair_commute (a b : Fin 7) :
    Commute (probe a * star (aligner a)) (probe b * star (aligner a)) := by
  rw [aligned_probe_real]
  exact Quaternion.coe_commute _ _

private theorem aligned_probe_inside (a b : Fin 7) :
    normSq (probe b * star (aligner a)) < 1 := by
  simpa only [map_mul, normSq_star, aligner_normSq, mul_one] using probes_inside b

private theorem pairing_right_unit (u : ℍ) (hu : normSq u = 1) (q r : ℍ) :
    (q * star u) * star (r * star u) = q * star r := by
  have hu' : star u * u = 1 := by rw [star_mul_self, hu, coe_one]
  simp only [star_mul, star_star]
  calc
    (q * star u) * (u * star r) = q * (star u * u) * star r := by
      simp only [mul_assoc]
    _ = q * star r := by rw [hu', mul_one]

/-- The actual real pairings on all seven probes follow from commuting-line
agreement and right-unit invariance; no full quaternionic kernel formula is
supplied as a hypothesis. The line agreement is needed only inside the ball. -/
-- Review role: MAIN | QuaternionicLineRestriction.probe_pairing_eq_cubic
theorem probe_pairing_eq_cubic (k : ℍ → ℍ → ℝ)
    (htransport : ∀ (u : ℍ), normSq u = 1 → ∀ q r,
      k (q * star u) (r * star u) = k q r)
    (hline : ∀ q r, normSq q < 1 → normSq r < 1 → Commute q r →
      k q r = (powerKernel 3 q r).re) (a b : Fin 7) :
    k (probe a) (probe b) = (powerKernel 3 (probe a) (probe b)).re := by
  rw [← htransport (aligner a) (aligner_normSq a)]
  rw [hline _ _ (aligned_probe_inside a a) (aligned_probe_inside a b)
    (aligned_pair_commute a b)]
  unfold powerKernel
  rw [pairing_right_unit (aligner a) (aligner_normSq a)]

/-- No real Hilbert section family can realize both this maintained
commuting-line comparison and its right-unit invariance. -/
-- Review role: MAIN | QuaternionicLineRestriction.no_gram_of_line_restriction
theorem no_gram_of_line_restriction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℍ → ℍ → ℝ) (v : Fin 7 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ = k (probe a) (probe b))
    (htransport : ∀ (u : ℍ), normSq u = 1 → ∀ q r,
      k (q * star u) (r * star u) = k q r)
    (hline : ∀ q r, normSq q < 1 → normSq r < 1 → Commute q r →
      k q r = (powerKernel 3 q r).re) : False := by
  apply QuaternionicCubicPositivity.no_gram_realization v
  intro a b
  exact (hgram a b).trans (probe_pairing_eq_cubic k htransport hline a b)


/-! The same finite transports also propagate only a local scalar jet. -/

open Filter Asymptotics
open scoped Topology

private theorem radius_probe_scale (t : ℝ) (a : Fin 7) :
    QuaternionicKernelJetPositivity.probe t a =
      t • QuaternionicKernelJetPositivity.probe 1 a := by
  fin_cases a <;> apply Quaternion.ext <;>
    simp [QuaternionicKernelJetPositivity.probe, iUnit, jUnit, kUnit]

private theorem aligned_radius_probe_real (t : ℝ) (a : Fin 7) :
    QuaternionicKernelJetPositivity.probe t a * star (aligner a) =
      ((if a = 0 then 0 else t : ℝ) : ℍ) := by
  fin_cases a <;> apply Quaternion.ext <;>
    simp [QuaternionicKernelJetPositivity.probe, aligner, iUnit, jUnit, kUnit]

/-- Commuting-line agreement need only hold to the scalar second jet, with a
little-o remainder. Exact right-unit invariance transfers that SAME local jet
to all 49 probe comparisons. No global power formula is required. -/
-- Review role: MAIN | QuaternionicLineRestriction.probe_jets_of_commuting_lines
theorem probe_jets_of_commuting_lines (k : ℍ → ℍ → ℝ) (a₀ a₁ a₂ : ℝ)
    (htransport : ∀ (u : ℍ), normSq u = 1 → ∀ q r,
      k (q * star u) (r * star u) = k q r)
    (hline : ∀ q r, Commute q r →
      (fun t : ℝ => k (t • q) (t • r) -
        QuaternionicKernelJetPositivity.jetReadout a₀ a₁ a₂ (t • q) (t • r))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) (a b : Fin 7) :
    (fun t : ℝ => k (QuaternionicKernelJetPositivity.probe t a)
        (QuaternionicKernelJetPositivity.probe t b) -
      QuaternionicKernelJetPositivity.jetReadout a₀ a₁ a₂
        (QuaternionicKernelJetPositivity.probe t a)
        (QuaternionicKernelJetPositivity.probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4) := by
  let q := QuaternionicKernelJetPositivity.probe 1 a * star (aligner a)
  let r := QuaternionicKernelJetPositivity.probe 1 b * star (aligner a)
  have hc : Commute q r := by
    dsimp [q, r]
    rw [aligned_radius_probe_real]
    exact Quaternion.coe_commute _ _
  have hqr (t : ℝ) : t • q =
      QuaternionicKernelJetPositivity.probe t a * star (aligner a) ∧
      t • r = QuaternionicKernelJetPositivity.probe t b * star (aligner a) := by
    constructor
    · dsimp [q]
      rw [radius_probe_scale t a, QuaternionicBoundaryObstruction.real_smul_mul]
    · dsimp [r]
      rw [radius_probe_scale t b, QuaternionicBoundaryObstruction.real_smul_mul]
  have heq (t : ℝ) :
      k (t • q) (t • r) -
        QuaternionicKernelJetPositivity.jetReadout a₀ a₁ a₂ (t • q) (t • r) =
      k (QuaternionicKernelJetPositivity.probe t a)
        (QuaternionicKernelJetPositivity.probe t b) -
        QuaternionicKernelJetPositivity.jetReadout a₀ a₁ a₂
          (QuaternionicKernelJetPositivity.probe t a)
          (QuaternionicKernelJetPositivity.probe t b) := by
    rw [(hqr t).1, (hqr t).2, htransport (aligner a) (aligner_normSq a)]
    unfold QuaternionicKernelJetPositivity.jetReadout
    rw [pairing_right_unit (aligner a) (aligner_normSq a)]
  simpa only [heq] using hline q r hc

/-- The real Gram positivity of an actual section family bounds the common
commuting-line coefficient. The only transport supplied is the invariance of
its real pairings under the existing quaternionic right-unit action. -/
-- Review role: MAIN | QuaternionicLineRestriction.coefficient_nonpos_of_line_jets
theorem coefficient_nonpos_of_line_jets {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℍ → E) (a₀ a₁ a₂ : ℝ)
    (htransport : ∀ (u : ℍ), normSq u = 1 → ∀ q r,
      ⟪v (q * star u), v (r * star u)⟫_ℝ = ⟪v q, v r⟫_ℝ)
    (hline : ∀ q r, Commute q r →
      (fun t : ℝ => ⟪v (t • q), v (t • r)⟫_ℝ -
        QuaternionicKernelJetPositivity.jetReadout a₀ a₁ a₂ (t • q) (t • r))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) : a₂ ≤ 0 := by
  apply QuaternionicKernelJetPositivity.coefficient_nonpos_of_section_jets
    (fun t a => v (QuaternionicKernelJetPositivity.probe t a)) a₀ a₁ a₂
  exact probe_jets_of_commuting_lines (fun q r => ⟪v q, v r⟫_ℝ)
    a₀ a₁ a₂ htransport hline

end Drk.FPL.QuaternionicLineRestriction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
