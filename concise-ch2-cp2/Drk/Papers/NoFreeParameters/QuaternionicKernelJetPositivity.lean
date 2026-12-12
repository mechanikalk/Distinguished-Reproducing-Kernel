import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
A local second-jet obstruction, before any complete cubic kernel is selected.
On the origin and opposite radius-t quaternion axes, the same real coefficient
vector [-6,1,1,1,1,1,1] annihilates constant and linear pairing terms. The energy
of the quadratic scalar pairing is -12 a₂ t⁴. Any finite family of real Gram
readouts with these second jets and o(t⁴) remainders therefore has a₂ ≤ 0.

The Hilbert-space target is entirely real and unrestricted in dimension. The
only quaternionic data is the calculated local probe pairing. Identifying the
candidate's actual scalar readouts and their coefficient a₂ with these jets
remains explicit. No complex scalar line, global kernel formula, transport
category, determinant character, or interchange of derivative and limit is
assumed or asserted.
-/

noncomputable section
namespace Drk.FPL.QuaternionicKernelJetPositivity

open Quaternion QuaternionicGeneratorContraction
open Filter Asymptotics
open scoped BigOperators InnerProductSpace Topology

local notation "ℍ" => Quaternion ℝ

/-- The same symmetric test packet at an arbitrary real radius. -/
-- Review role: SUPPORT | QuaternionicKernelJetPositivity.probe
def probe (t : ℝ) : Fin 7 → ℍ :=
  ![0, t • iUnit, (-t) • iUnit, t • jUnit, (-t) • jUnit,
    t • kUnit, (-t) • kUnit]

/-- The real second-order readout in the full quaternionic pairing. -/
-- Review role: SUPPORT | QuaternionicKernelJetPositivity.jetReadout
def jetReadout (a₀ a₁ a₂ : ℝ) (q r : ℍ) : ℝ :=
  a₀ + a₁ * (q * star r).re + a₂ * ((q * star r) ^ 2).re

/-- The real Gram energy of the previously fixed seven coefficients. -/
-- Review role: SUPPORT | QuaternionicKernelJetPositivity.energy
def energy (G : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ a, ∑ b, QuaternionicCubicPositivity.coefficient a *
    QuaternionicCubicPositivity.coefficient b * G a b

/-- These probes approach the origin through the interior of every local ball. -/
-- Review role: MAIN | QuaternionicKernelJetPositivity.probe_normSq
theorem probe_normSq (t : ℝ) (a : Fin 7) :
    Quaternion.normSq (probe t a) = if a = 0 then 0 else t ^ 2 := by
  fin_cases a <;>
    norm_num [probe, iUnit, jUnit, kUnit, Quaternion.normSq_def', pow_two]

/-- Constant and linear contributions cancel exactly; the quadratic term has
negative energy for a positive coefficient at every nonzero radius. -/
-- Review role: MAIN | QuaternionicKernelJetPositivity.polynomial_energy
theorem polynomial_energy (a₀ a₁ a₂ t : ℝ) :
    energy (fun a b => jetReadout a₀ a₁ a₂ (probe t a) (probe t b)) =
      -12 * a₂ * t ^ 4 := by
  norm_num [energy, jetReadout, probe, QuaternionicCubicPositivity.coefficient,
    iUnit, jUnit, kUnit, Fin.sum_univ_succ, pow_two]
  ring

-- Review role: SUPPORT | QuaternionicKernelJetPositivity.energy_sub
private theorem energy_sub (G H : Fin 7 → Fin 7 → ℝ) :
    energy (fun a b => G a b - H a b) = energy G - energy H := by
  simp only [energy, mul_sub, Finset.sum_sub_distrib]

/-- Only the finitely many local real readouts are identified. Their separate
small remainders combine into a small remainder of the actual Gram energy. -/
-- Review role: BRIDGE | QuaternionicKernelJetPositivity.energy_remainder
theorem energy_remainder (G : ℝ → Fin 7 → Fin 7 → ℝ) (a₀ a₁ a₂ : ℝ)
    (hjet : ∀ a b,
      (fun t => G t a b - jetReadout a₀ a₁ a₂ (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) :
    (fun t => energy (G t) - (-12 * a₂ * t ^ 4))
      =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4) := by
  have hsum : (fun t => energy (fun a b =>
      G t a b - jetReadout a₀ a₁ a₂ (probe t a) (probe t b)))
      =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4) := by
    unfold energy
    apply Asymptotics.IsLittleO.sum
    intro a ha
    apply Asymptotics.IsLittleO.sum
    intro b hb
    exact (hjet a b).const_mul_left
      (QuaternionicCubicPositivity.coefficient a * QuaternionicCubicPositivity.coefficient b)
  simpa only [energy_sub, polynomial_energy] using hsum

/-- The negative leading energy is a genuine punctured local limit. -/
-- Review role: MAIN | QuaternionicKernelJetPositivity.normalized_energy_limit
theorem normalized_energy_limit (G : ℝ → Fin 7 → Fin 7 → ℝ) (a₀ a₁ a₂ : ℝ)
    (hjet : ∀ a b,
      (fun t => G t a b - jetReadout a₀ a₁ a₂ (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) :
    Tendsto (fun t => energy (G t) / t ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (-12 * a₂)) := by
  have hr := (energy_remainder G a₀ a₁ a₂ hjet).tendsto_div_nhds_zero
  have hlim : Tendsto
      (fun t => -12 * a₂ + (energy (G t) - (-12 * a₂ * t ^ 4)) / t ^ 4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-12 * a₂)) := by
    simpa using (tendsto_const_nhds.add hr)
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  field_simp [ht0]
  ring

/-- Eventual nonnegative Gram energy already forbids a positive quadratic
coefficient, independently of a specific Hilbert-space realization. -/
-- Review role: MAIN | QuaternionicKernelJetPositivity.coefficient_nonpos
theorem coefficient_nonpos (G : ℝ → Fin 7 → Fin 7 → ℝ) (a₀ a₁ a₂ : ℝ)
    (hjet : ∀ a b,
      (fun t => G t a b - jetReadout a₀ a₁ a₂ (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4))
    (hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 ≤ energy (G t)) : a₂ ≤ 0 := by
  have hratio : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 ≤ energy (G t) / t ^ 4 := by
    filter_upwards [hpos] with t ht
    exact div_nonneg ht (by positivity)
  have h := ge_of_tendsto (normalized_energy_limit G a₀ a₁ a₂ hjet) hratio
  linarith

/-- The real norm supplies Gram positivity for the same seven actual sections. -/
-- Review role: BRIDGE | QuaternionicKernelJetPositivity.section_energy_nonneg
theorem section_energy_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 7 → E) :
    0 ≤ energy (fun a b => ⟪v a, v b⟫_ℝ) := by
  have h := real_inner_self_nonneg
    (x := ∑ a, QuaternionicCubicPositivity.coefficient a • v a)
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
  exact h

/-- Any real Hilbert section family with these local scalar jets has
nonpositive quadratic coefficient. No global pointwise power is required. -/
-- Review role: MAIN | QuaternionicKernelJetPositivity.coefficient_nonpos_of_section_jets
theorem coefficient_nonpos_of_section_jets {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℝ → Fin 7 → E) (a₀ a₁ a₂ : ℝ)
    (hjet : ∀ a b,
      (fun t => ⟪v t a, v t b⟫_ℝ - jetReadout a₀ a₁ a₂ (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) : a₂ ≤ 0 := by
  apply coefficient_nonpos (fun t a b => ⟪v t a, v t b⟫_ℝ) a₀ a₁ a₂ hjet
  exact Filter.Eventually.of_forall (fun t => section_energy_nonneg (v t))

/-- Gram positivity survives pointwise convergence of the finitely many REAL
evaluated pairings. The presentation stages use the same Hilbert metric;
no continuity of a spatial derivative decoder is required. -/
-- Review role: BRIDGE | QuaternionicKernelJetPositivity.energy_nonneg_of_section_limits
theorem energy_nonneg_of_section_limits {J E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (l : Filter J) [l.NeBot]
    (v : J → Fin 7 → E) (G : Fin 7 → Fin 7 → ℝ)
    (hlimit : ∀ a b, Tendsto (fun j => ⟪v j a, v j b⟫_ℝ) l (𝓝 (G a b))) :
    0 ≤ energy G := by
  have he : Tendsto (fun j => energy (fun a b => ⟪v j a, v j b⟫_ℝ))
      l (𝓝 (energy G)) := by
    unfold energy
    apply tendsto_finset_sum
    intro a _
    apply tendsto_finset_sum
    intro b _
    exact tendsto_const_nhds.mul (hlimit a b)
  exact ge_of_tendsto he
    (Filter.Eventually.of_forall (fun j => section_energy_nonneg (v j)))

/-- The local obstruction can be applied after finite section evaluations
have converged. Only scalar pairings are passed through the presentation
limit, followed by the separately established local jet calculation. -/
-- Review role: BRIDGE | QuaternionicKernelJetPositivity.coefficient_nonpos_of_evaluated_limits
theorem coefficient_nonpos_of_evaluated_limits {J E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : Filter J) [l.NeBot] (v : ℝ → J → Fin 7 → E)
    (G : ℝ → Fin 7 → Fin 7 → ℝ) (a₀ a₁ a₂ : ℝ)
    (hlimit : ∀ t a b, Tendsto (fun j => ⟪v t j a, v t j b⟫_ℝ) l (𝓝 (G t a b)))
    (hjet : ∀ a b,
      (fun t => G t a b - jetReadout a₀ a₁ a₂ (probe t a) (probe t b))
        =o[𝓝[≠] (0 : ℝ)] (fun t => t ^ 4)) : a₂ ≤ 0 := by
  apply coefficient_nonpos G a₀ a₁ a₂ hjet
  exact Filter.Eventually.of_forall (fun t =>
    energy_nonneg_of_section_limits l (v t) (G t) (hlimit t))

end Drk.FPL.QuaternionicKernelJetPositivity
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
