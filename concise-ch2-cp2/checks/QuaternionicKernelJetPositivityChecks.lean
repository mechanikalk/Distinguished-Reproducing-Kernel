import Drk.Papers.NoFreeParameters.QuaternionicKernelJetPositivity

/-! The local obstruction tests a real scalar second jet, not a complete cubic
formula or a chosen complex evaluation line. The zero-coefficient case remains
consistent; a sixth-order error cannot repair a positive second coefficient. -/

noncomputable section
open Drk.FPL Drk.FPL.QuaternionicKernelJetPositivity
open Filter Asymptotics
open scoped Topology InnerProductSpace

example (a : Fin 7) : Quaternion.normSq (probe (1 / 2) a) < 1 := by
  rw [probe_normSq]
  split_ifs <;> norm_num

example (a₀ a₁ t : ℝ) :
    energy (fun a b => jetReadout a₀ a₁ 0 (probe t a) (probe t b)) = 0 := by
  rw [polynomial_energy]
  ring

-- This is the quadratic contribution underlying the earlier -9/4 cubic test.
example : energy (fun a b => jetReadout 1 2 1
    (probe (1 / 2) a) (probe (1 / 2) b)) = -(3 / 4 : ℝ) := by
  rw [polynomial_energy]
  norm_num

-- Nonzero sixth-order diagonal errors leave the same strictly negative leading energy.
example : Tendsto (fun t : ℝ =>
    energy (fun a b => jetReadout 1 3 3 (probe t a) (probe t b) +
      if a = b then t ^ 6 else 0) / t ^ 4)
    (𝓝[≠] 0) (𝓝 (-36)) := by
  convert normalized_energy_limit
    (fun t a b => jetReadout 1 3 3 (probe t a) (probe t b) +
      if a = b then t ^ 6 else 0) 1 3 3 ?_ using 1 <;> try norm_num
  intro a b
  by_cases hab : a = b
  · simpa [hab] using
      (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 4 < 6)).mono
        nhdsWithin_le_nhds
  · simp [hab]

-- A nonzero constant real section family has a₂=0 and satisfies the hypotheses.
example : (0 : ℝ) ≤ 0 := by
  apply coefficient_nonpos_of_section_jets (fun (_ : ℝ) (_ : Fin 7) => (1 : ℝ)) 1 0 0
  intro a b
  simp [jetReadout]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ → Fin 7 → E)
    (hjet : ∀ a b,
      (fun t => ⟪v t a, v t b⟫_ℝ - jetReadout 1 2 1 (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) : False := by
  have h := coefficient_nonpos_of_section_jets v 1 2 1 hjet
  norm_num at h

-- Alternating actual section signs do not converge, but all their pairings
-- do. Positivity transfer needs only those scalar evaluated limits.
example : 0 ≤ energy (fun _ _ => (1 : ℝ)) := by
  apply energy_nonneg_of_section_limits Filter.atTop
    (fun (j : ℕ) (_ : Fin 7) => (-1 : ℝ) ^ j)
  intro a b
  have heq (j : ℕ) : ⟪(-1 : ℝ) ^ j, (-1 : ℝ) ^ j⟫_ℝ = 1 := by
    change (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1
    rw [← mul_pow]
    norm_num
  simpa only [heq] using tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop)

-- A positive local coefficient cannot be rescued by realizing only scalar
-- limits, even when no Hilbert-space limit for the section vectors is given.
example {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : Filter J) [l.NeBot] (v : ℝ → J → Fin 7 → E)
    (hlimit : ∀ t a b, Tendsto (fun j => ⟪v t j a, v t j b⟫_ℝ) l
      (𝓝 (jetReadout 1 3 3 (probe t a) (probe t b)))) : False := by
  have h := coefficient_nonpos_of_evaluated_limits l v
    (fun t a b => jetReadout 1 3 3 (probe t a) (probe t b)) 1 3 3 hlimit
    (by intro a b; simp)
  norm_num at h

#print axioms probe_normSq
#print axioms polynomial_energy
#print axioms energy_remainder
#print axioms normalized_energy_limit
#print axioms coefficient_nonpos
#print axioms section_energy_nonneg
#print axioms coefficient_nonpos_of_section_jets
#print axioms energy_nonneg_of_section_limits
#print axioms coefficient_nonpos_of_evaluated_limits
