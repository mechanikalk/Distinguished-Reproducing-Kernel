import Drk.Papers.NoFreeParameters.QuaternionicLineRestriction

/-! These tests propagate a comparison on commuting interior pairs. The action
is the existing quaternionic boundary right action; its invariance and the
compact-line comparison remain explicit candidate obligations. -/

noncomputable section
open Quaternion Drk.FPL
open QuaternionicGeneratorContraction QuaternionicCubicPositivity QuaternionicLineRestriction
open scoped InnerProductSpace

-- The original two imaginary half-axis labels do not commute.
example : ¬ Commute (probe 1) (probe 3) := by
  change ¬ Commute ((1 / 2 : ℝ) • iUnit) ((1 / 2 : ℝ) • jUnit)
  intro h
  have heq := congrArg (fun q : Quaternion ℝ => q.imK) h.eq
  norm_num [iUnit, jUnit] at heq

-- The calculated right action changes this exact pair to a real first label.
example : probe 1 * star (aligner 1) = (1 / 2 : ℝ) • (1 : Quaternion ℝ) ∧
    probe 3 * star (aligner 1) = (1 / 2 : ℝ) • kUnit := by
  change ((1 / 2 : ℝ) • iUnit) * star iUnit = _ ∧
    ((1 / 2 : ℝ) • jUnit) * star iUnit = _
  constructor <;> apply Quaternion.ext <;> norm_num [iUnit, jUnit, kUnit]

-- Commutativity is now proved for ALL 49 transformed pairs, including zero.
example (a b : Fin 7) :
    Commute (probe a * star (aligner a)) (probe b * star (aligner a)) :=
  aligned_pair_commute a b

-- The noncommuting pair's real pairing is obtained from the supplied LINE law.
example (k : Quaternion ℝ → Quaternion ℝ → ℝ)
    (ht : ∀ u, normSq u = 1 → ∀ q r, k (q * star u) (r * star u) = k q r)
    (hl : ∀ q r, normSq q < 1 → normSq r < 1 → Commute q r →
      k q r = (powerKernel 3 q r).re) :
    k (probe 1) (probe 3) = (13 / 16 : ℝ) := by
  rw [probe_pairing_eq_cubic k ht hl]
  change ((1 + ((1 / 2 : ℝ) • iUnit) * star ((1 / 2 : ℝ) • jUnit)) ^ 3).re = _
  norm_num [iUnit, jUnit, pow_succ]

-- The final contradiction can use actual section pairings without supplying
-- an independent finite Gram identity.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Quaternion ℝ → E)
    (ht : ∀ u, normSq u = 1 → ∀ q r,
      ⟪v (q * star u), v (r * star u)⟫_ℝ = ⟪v q, v r⟫_ℝ)
    (hl : ∀ q r, normSq q < 1 → normSq r < 1 → Commute q r →
      ⟪v q, v r⟫_ℝ = (powerKernel 3 q r).re) : False := by
  exact no_gram_of_line_restriction (fun q r => ⟪v q, v r⟫_ℝ)
    (fun a => v (probe a)) (fun _ _ => rfl) ht hl

-- A positive degree-one comparison is genuinely different on the same real
-- line; positivity does not silently supply the cubic line hypothesis.
example :
    (powerKernel 1 ((1 / 2 : ℝ) • (1 : Quaternion ℝ))
      ((1 / 2 : ℝ) • (1 : Quaternion ℝ))).re = (5 / 4 : ℝ) ∧
    (powerKernel 3 ((1 / 2 : ℝ) • (1 : Quaternion ℝ))
      ((1 / 2 : ℝ) • (1 : Quaternion ℝ))).re = (125 / 64 : ℝ) := by
  constructor <;> norm_num [powerKernel, pow_succ]


open Filter Asymptotics
open scoped Topology

-- The local bound leaves the zero quadratic coefficient intact for a genuine
-- nonzero constant section family; only commuting-line jets are supplied.
example : (0 : ℝ) ≤ 0 := by
  apply coefficient_nonpos_of_line_jets (fun (_ : Quaternion ℝ) => (1 : ℝ)) 1 0 0
  · intros
    rfl
  · intro q r hcomm
    simp [QuaternionicKernelJetPositivity.jetReadout]

-- A positive local quadratic coefficient already contradicts Gram positivity,
-- without identifying the complete compact cubic on commuting pairs.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Quaternion ℝ → E)
    (ht : ∀ u, normSq u = 1 → ∀ q r,
      ⟪v (q * star u), v (r * star u)⟫_ℝ = ⟪v q, v r⟫_ℝ)
    (hl : ∀ q r, Commute q r →
      (fun t : ℝ => ⟪v (t • q), v (t • r)⟫_ℝ -
        QuaternionicKernelJetPositivity.jetReadout 1 3 3 (t • q) (t • r))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) : False := by
  have h := coefficient_nonpos_of_line_jets v 1 3 3 ht hl
  norm_num at h

#print axioms aligner_normSq
#print axioms actual_right_action
#print axioms aligned_probe_real
#print axioms aligned_pair_commute
#print axioms probe_pairing_eq_cubic
#print axioms no_gram_of_line_restriction

#print axioms probe_jets_of_commuting_lines
#print axioms coefficient_nonpos_of_line_jets
