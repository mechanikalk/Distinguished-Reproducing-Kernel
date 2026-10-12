-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicCubicEndpoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
A finite scalar Gram obstruction for the specified literal octonionic cubic
endpoint. Seventeen strictly interior labels suffice. All calculations retain
the existing Fano product and its parenthesization. The integral endpoint uses
only real linear combinations of actual full-valued kernel sections, and
excludes any positive sampling measure satisfying the displayed products;
there is no support assumption or invariant primitive-line premise.

This does not identify every octonionic reproductive candidate with this kernel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicCubicEndpointFiniteObstruction
open OctonionicBoundaryObstruction OctonionicCubicEndpoint MeasureTheory
open scoped BigOperators RealInnerProductSpace

-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.Packet
abbrev Packet := Option (Fin 8 × Bool)
-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.signRadius
def signRadius (s : Bool) : ℝ := if s then 1/2 else -1/2
-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.probe
def probe : Packet → Horizontal
  | none => 0
  | some (a,s) => marker a (signRadius s)
-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.coefficient
def coefficient : Packet → ℝ
  | none => -16
  | some _ => 1

-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.energy
def energy : ℝ := ∑ a, ∑ b,
  coefficient a * coefficient b * (kernel (probe a) (probe b)).1

private theorem coordinate_axis (a b : Fin 8) :
    coordinate (axis a) b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem coordinate_smul (a : Fin 8) (t : ℝ) (q : Horizontal) :
    coordinate (t • q) a = t * coordinate q a := by
  fin_cases a <;> simp [coordinate]

private theorem product_axis_real (q : Horizontal) (a : Fin 8) :
    (octMul (octConj q) (axis a)).1 = coordinate q a := by
  fin_cases a <;> simp [axis, OctonionicCubicEndpoint.one, coordinate, octMul, octConj, gram, Fin.sum_univ_succ]

private theorem marker_pair_real (a b : Fin 8) (s t : ℝ) :
    (kernel (marker a s) (marker b t)).1 =
      (1 - t * s * (if a = b then 1 else 0)) /
        (1 - 2*t*s*(if a = b then 1 else 0) + t^2*s^2)^2 := by
  rw [kernel_axis]
  simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, product_axis_real, denominator]
  rw [marker_normSq]
  simp only [marker, coordinate_smul, coordinate_axis]
  change _ * (1 - t * (s * _)) = _
  ring

/-- Every non-origin pair reduces to diagonal, opposite, or orthogonal data. -/
-- Review role: BRIDGE | OctonionicCubicEndpointFiniteObstruction.signed_axis_pair
theorem signed_axis_pair (a b : Fin 8) (s t : Bool) :
    (kernel (probe (some (a,s))) (probe (some (b,t)))).1 =
      if a = b then (if s = t then 64/27 else 64/125) else 256/289 := by
  simp only [probe, marker_pair_real]
  by_cases h : a = b <;> cases s <;> cases t <;> norm_num [signRadius, h]

/-- The seventeen tested labels are all strictly interior. -/
-- Review role: BRIDGE | OctonionicCubicEndpointFiniteObstruction.probes_inside
theorem probes_inside (a : Packet) : normSq (probe a) < 1 := by
  cases a with
  | none => norm_num [probe, normSq, gram]
  | some a =>
    rcases a with ⟨a,s⟩
    rw [probe, marker_normSq]
    cases s <;> norm_num [signRadius]

private theorem signed_axis_row (a : Fin 8) (s : Bool) :
    (∑ b : Fin 8, ∑ t : Bool,
      (kernel (probe (some (a,s))) (probe (some (b,t)))).1) =
      64/27 + 64/125 + 14*(256/289 : ℝ) := by
  have hentry (b : Fin 8) :
      (∑ t : Bool, (kernel (probe (some (a,s))) (probe (some (b,t)))).1) =
        (512/289 : ℝ) + if b = a then (64/27 + 64/125 - 512/289) else 0 := by
    by_cases h : b = a
    · subst b
      cases s <;> norm_num [Fintype.sum_bool, signed_axis_pair]
    · cases s <;> norm_num [Fintype.sum_bool, signed_axis_pair, h, Ne.symm h]
  simp_rw [hentry]
  norm_num [Finset.sum_add_distrib]

/-- Exact real Gram defect of the origin and sixteen signed half-axis labels. -/
-- Review role: MAIN | OctonionicCubicEndpointFiniteObstruction.negative_energy
theorem negative_energy : energy = -(11177728 / 975375 : ℝ) := by
  have hnone : probe none = 0 := rfl
  have hrow (a : Fin 8) (s : Bool) :
      (∑ b : Packet, coefficient b * (kernel (probe (some (a,s))) (probe b)).1) =
        -16 + 64/27 + 64/125 + 14*(256/289 : ℝ) := by
    rw [Fintype.sum_option]
    simp only [coefficient, hnone, kernel_zero_right, OctonionicCubicEndpoint.one,
      _root_.one_mul, Fintype.sum_prod_type]
    rw [signed_axis_row]
    ring
  have horigin : (∑ b : Packet, coefficient b * (kernel (probe none) (probe b)).1) = 0 := by
    simp [hnone, kernel_zero_left, OctonionicCubicEndpoint.one, coefficient,
      Fintype.sum_option]
  unfold energy
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Fintype.sum_option, horigin]
  have hcoef (p : Fin 8 × Bool) : coefficient (some p) = 1 := rfl
  simp only [hcoef, mul_zero, zero_add, _root_.one_mul, Fintype.sum_prod_type]
  simp_rw [hrow]
  norm_num

/-- Any real Hilbert realization of these scalar pairings is impossible. -/
-- Review role: MAIN | OctonionicCubicEndpointFiniteObstruction.no_gram_realization
theorem no_gram_realization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : Packet → H)
    (hgram : ∀ a b, inner ℝ (v a) (v b) = (kernel (probe a) (probe b)).1) : False := by
  have h := real_inner_self_nonneg (x := ∑ a, coefficient a • v a)
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hgram,
    ← mul_assoc] at h
  change 0 ≤ energy at h
  rw [negative_energy] at h
  norm_num at h

/-- Full eight-coordinate Euclidean realization of the literal real pairing. -/
-- Review role: SUPPORT | OctonionicCubicEndpointFiniteObstruction.euclidean
def euclidean (q : Horizontal) : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (coordinate q)

private theorem euclidean_inner (p q : Horizontal) :
    inner ℝ (euclidean p) (euclidean q) = (octMul (octConj p) q).1 := by
  rw [PiLp.inner_apply]
  simp [euclidean, coordinate, octMul, octConj, gram, Fin.sum_univ_succ]
  ring

private theorem section_product_nonneg (q : Horizontal) :
    0 ≤ ∑ a : Packet, ∑ b : Packet, coefficient a * coefficient b *
      (octMul (kernel (probe a) q) (kernel q (probe b))).1 := by
  have h := real_inner_self_nonneg
    (x := ∑ a : Packet, coefficient a • euclidean (kernel q (probe a)))
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    euclidean_inner, kernel_conj, ← mul_assoc] at h
  exact h

/-- Literal ordered reproduction at just these labels is impossible under
any positive sampling measure. No restriction on the sampled labels occurs. -/
-- Review role: MAIN | OctonionicCubicEndpointFiniteObstruction.no_positive_reproducing_measure
theorem no_positive_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hInt : ∀ a b : Packet, Integrable (fun x =>
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b))) μ)
    (hrep : ∀ a b : Packet, (∫ x,
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b)) ∂μ) =
        kernel (probe a) (probe b)) : False := by
  let R : Horizontal →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Vertical
  let f : Packet → Packet → X → ℝ := fun a b x => coefficient a * coefficient b *
    (octMul (kernel (probe a) (label x)) (kernel (label x) (probe b))).1
  have hI (a b : Packet) : Integrable (f a b) μ :=
    (R.integrable_comp (hInt a b)).const_mul (coefficient a * coefficient b)
  have hR (a b : Packet) : (∫ x, f a b x ∂μ) =
      coefficient a * coefficient b * (kernel (probe a) (probe b)).1 := by
    change (∫ x, (coefficient a * coefficient b) *
      R (octMul (kernel (probe a) (label x)) (kernel (label x) (probe b))) ∂μ) = _
    rw [integral_const_mul, R.integral_comp_comm (hInt a b), hrep a b]
    rfl
  have hsum : (∫ x, ∑ a : Packet, ∑ b : Packet, f a b x ∂μ) = energy := by
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hI a b))]
    simp_rw [integral_finset_sum _ (fun b _ => hI _ b), hR]
    rfl
  have hnonneg : 0 ≤ ∫ x, ∑ a : Packet, ∑ b : Packet, f a b x ∂μ :=
    integral_nonneg (fun x => section_product_nonneg (label x))
  rw [hsum, negative_energy] at hnonneg
  norm_num at hnonneg

end Drk.FPL.OctonionicCubicEndpointFiniteObstruction
