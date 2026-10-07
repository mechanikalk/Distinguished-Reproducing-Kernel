import SelbergZeta.QuotientSobolev
import Mathlib.Analysis.Normed.Operator.Extend

/-! The smooth automorphic energy core is a vector space, with a linear map
of dense range into the quotient Sobolev completion. This permits extending
bounded local differential maps without assuming any extra regularity of
completed elements. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set UpperHalfPlane
open scoped ContDiff

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

theorem quotientLiftCoordinates_add (q r : Quotient (MulAction.orbitRel G ℍ) → ℂ) :
    quotientLiftCoordinates (q + r) = quotientLiftCoordinates q + quotientLiftCoordinates r := rfl

theorem quotientLiftCoordinates_smul (c : ℂ) (q : Quotient (MulAction.orbitRel G ℍ) → ℂ) :
    quotientLiftCoordinates (c • q) = c • quotientLiftCoordinates q := rfl

theorem quotientFrameDerivative_add (q r : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im})
    (hr : ContDiffOn ℝ ∞ (quotientLiftCoordinates r) {w : ℂ | 0 < w.im}) (e : ℂ) :
    quotientFrameDerivative (q + r) e = quotientFrameDerivative q e + quotientFrameDerivative r e := by
  funext z
  simp only [quotientFrameDerivative, quotientLiftCoordinates_add, Pi.add_apply,
    fderiv_add (hq.differentiableOn (by simp) _ z.im_pos |>.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
      (hr.differentiableOn (by simp) _ z.im_pos |>.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)), ContinuousLinearMap.add_apply, smul_add]

theorem quotientFrameDerivative_smul (c : ℂ) (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im}) (e : ℂ) :
    quotientFrameDerivative (c • q) e = c • quotientFrameDerivative q e := by
  funext z
  simp only [quotientFrameDerivative, quotientLiftCoordinates_smul, Pi.smul_apply,
    fderiv_const_smul (hq.differentiableOn (by simp) _ z.im_pos |>.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)), ContinuousLinearMap.smul_apply,
    smul_comm z.im c]

def quotientSmoothCore (D : Set ℍ) : Submodule ℂ (Quotient (MulAction.orbitRel G ℍ) → ℂ) where
  carrier := {q | ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {w : ℂ | 0 < w.im} ∧
    MemLp q 2 (orbitMeasure volume D) ∧
    MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D) ∧
    MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)}
  zero_mem' := by
    have hz (e : ℂ) : quotientFrameDerivative (G := G) 0 e = 0 := by
      funext z
      change z.im • (fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) (z : ℂ)) e = 0
      simp
    exact ⟨contDiffOn_const, MemLp.zero, (hz 1).symm ▸ MemLp.zero, (hz Complex.I).symm ▸ MemLp.zero⟩
  add_mem' := by
    intro q r hq hr
    refine ⟨hq.1.add hr.1, hq.2.1.add hr.2.1, ?_, ?_⟩
    · rw [quotientFrameDerivative_add q r hq.1 hr.1]
      exact hq.2.2.1.add hr.2.2.1
    · rw [quotientFrameDerivative_add q r hq.1 hr.1]
      exact hq.2.2.2.add hr.2.2.2
  smul_mem' := by
    intro c q hq
    refine ⟨hq.1.const_smul c, hq.2.1.const_smul c, ?_, ?_⟩
    · rw [quotientFrameDerivative_smul c q hq.1]
      exact hq.2.2.1.const_smul c
    · rw [quotientFrameDerivative_smul c q hq.1]
      exact hq.2.2.2.const_smul c

def quotientSmoothCoreJet (D : Set ℍ) :
    quotientSmoothCore (G := G) D →ₗ[ℂ] quotientEnergyJet (G := G) D where
  toFun q := quotientSmoothJet D q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  map_add' q r := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact MemLp.toLp_add q.2.2.1 r.2.2.1
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (q + r).2.2.2.1.toLp _ = _
        simp only [Submodule.coe_add, quotientFrameDerivative_add q.1 r.1 q.2.1 r.2.1]
        exact MemLp.toLp_add q.2.2.2.1 r.2.2.2.1
      · change (q + r).2.2.2.2.toLp _ = _
        simp only [Submodule.coe_add, quotientFrameDerivative_add q.1 r.1 q.2.1 r.2.1]
        exact MemLp.toLp_add q.2.2.2.2 r.2.2.2.2
  map_smul' c q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact MemLp.toLp_const_smul c q.2.2.1
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (c • q).2.2.2.1.toLp _ = _
        simp only [Submodule.coe_smul, quotientFrameDerivative_smul c q.1 q.2.1]
        exact MemLp.toLp_const_smul c q.2.2.2.1
      · change (c • q).2.2.2.2.toLp _ = _
        simp only [Submodule.coe_smul, quotientFrameDerivative_smul c q.1 q.2.1]
        exact MemLp.toLp_const_smul c q.2.2.2.2

theorem quotientSmoothCoreJet_range (D : Set ℍ) :
    Set.range (quotientSmoothCoreJet (G := G) D) = quotientSmoothJets (G := G) D := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.2.1, rfl⟩
  · rintro ⟨q, hv, hx, hy, hs, rfl⟩
    exact ⟨⟨q, hs, hv, hx, hy⟩, rfl⟩

theorem quotientSmoothJets_span (D : Set ℍ) :
    (Submodule.span ℂ (quotientSmoothJets (G := G) D) : Set (quotientEnergyJet (G := G) D)) =
      quotientSmoothJets (G := G) D := by
  rw [← quotientSmoothCoreJet_range]
  change ((Submodule.span ℂ ((quotientSmoothCoreJet (G := G) D).range :
    Set (quotientEnergyJet (G := G) D))) : Set (quotientEnergyJet (G := G) D)) = _
  rw [Submodule.span_eq]
  rfl

def quotientSmoothCoreInclusion (D : Set ℍ) :
    quotientSmoothCore (G := G) D →ₗ[ℂ] quotientSobolev (G := G) D :=
  (quotientSmoothCoreJet D).codRestrict _ (fun q ↦
    quotientSmoothJet_mem D q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.2.1)

theorem quotientSmoothCoreInclusion_denseRange (D : Set ℍ) :
    DenseRange (quotientSmoothCoreInclusion (G := G) D) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, hv, hd⟩ := quotientSobolev_approximation D u hε
  change v ∈ (Submodule.span ℂ (quotientSmoothJets (G := G) D) :
    Set (quotientEnergyJet (G := G) D)) at hv
  rw [quotientSmoothJets_span, ← quotientSmoothCoreJet_range] at hv
  obtain ⟨q, rfl⟩ := hv
  exact ⟨quotientSmoothCoreInclusion D q, ⟨q, rfl⟩, by
    simpa only [dist_eq_norm, ← Submodule.coe_norm, Submodule.coe_sub] using hd⟩

end SelbergZeta
