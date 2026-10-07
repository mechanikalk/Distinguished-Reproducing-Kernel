import SelbergZeta.QuotientSobolevDense
import SelbergZeta.EnergyResolvent

/-!
The variational quotient Laplacian is now constructed using the proved
density theorem, rather than a supplied dense inclusion. Its self-adjointness,
nonnegativity, and weak Dirichlet characterization do not require Rellich
compactness. Geometric identification of the operator domain and smoothness
of eigenfunctions require further quotient regularity results. A discrete
eigenbasis additionally requires compactness.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

open MeasureTheory Set UpperHalfPlane
open scoped InnerProductSpace ContDiff

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ] [ProperlyDiscontinuousSMul G ℍ]
  (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
    {w : ℂ | 0 < w.im})
  {D : Set ℍ} (hD : IsOpen D)
  (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)
  [IsFiniteMeasure (volume.restrict D)]

def quotientWeakLaplacian :
    Lp ℂ 2 (orbitMeasure (G := G) volume D) →ₗ.[ℂ] Lp ℂ 2 (orbitMeasure (G := G) volume D) := by
  letI : CompleteSpace (quotientSobolev (G := G) D) := quotientSobolev_completeSpace (G := G) D
  exact energyOperator (V := quotientSobolev (G := G) D)
    (H := Lp ℂ 2 (orbitMeasure (G := G) volume D)) (quotientSobolevInclusion (G := G) D)
    (quotientSobolevInclusion_denseRange (G := G) ha hD hdisj) 1

theorem quotientWeakLaplacian_selfAdjoint :
    IsSelfAdjoint (quotientWeakLaplacian ha hD hdisj) := by
  unfold quotientWeakLaplacian
  apply energyOperator_selfAdjoint

theorem quotientWeakLaplacian_nonnegative (u : (quotientWeakLaplacian ha hD hdisj).domain) :
    0 ≤ (inner ℂ (quotientWeakLaplacian ha hD hdisj u)
      (u : Lp ℂ 2 (orbitMeasure (G := G) volume D))).re := by
  unfold quotientWeakLaplacian at u ⊢
  apply energyOperator_nonnegative
  exact quotientSobolevInclusion_contracts (G := G) D

omit [ProperlyDiscontinuousSMul G ℍ] [IsFiniteMeasure (volume.restrict D)] in
/-- Unique weak solution of the shifted quotient equation. -/
theorem quotientDirichlet_weak_solution (D : Set ℍ)
    (f : Lp ℂ 2 (orbitMeasure (G := G) volume D)) :
    ∃! u : quotientSobolev (G := G) D, ∀ v : quotientSobolev (G := G) D,
      inner ℂ (quotientSobolevInclusion (G := G) D u) (quotientSobolevInclusion (G := G) D v) +
        quotientDirichletForm D u v = inner ℂ f (quotientSobolevInclusion (G := G) D v) := by
  letI : CompleteSpace (quotientSobolev (G := G) D) := quotientSobolev_completeSpace (G := G) D
  refine ⟨ContinuousLinearMap.adjoint (𝕜 := ℂ) (quotientSobolevInclusion (G := G) D) f, ?_, ?_⟩
  · intro v
    have h := ContinuousLinearMap.adjoint_inner_left (𝕜 := ℂ)
      (quotientSobolevInclusion (G := G) D) v f
    exact (quotientSobolev_inner (G := G) D _ v).symm.trans h
  · intro u hu
    apply energyResolvent_weak_unique (V := quotientSobolev (G := G) D)
      (H := Lp ℂ 2 (orbitMeasure (G := G) volume D)) (quotientSobolevInclusion (G := G) D) f u
    intro v
    exact (quotientSobolev_inner (G := G) D u v).trans (hu v)

set_option maxHeartbeats 800000 in
/-- The operator graph is exactly the unshifted weak Dirichlet equation. -/
theorem quotientWeakLaplacian_graph_iff
    (x f : Lp ℂ 2 (orbitMeasure (G := G) volume D)) :
    (∃ hx : x ∈ (quotientWeakLaplacian ha hD hdisj).domain,
      quotientWeakLaplacian ha hD hdisj ⟨x, hx⟩ = f) ↔
    ∃ u : quotientSobolev (G := G) D, quotientSobolevInclusion (G := G) D u = x ∧
      ∀ v : quotientSobolev (G := G) D,
        quotientDirichletForm D u v = inner ℂ f (quotientSobolevInclusion (G := G) D v) := by
  unfold quotientWeakLaplacian
  rw [energyOperator_graph_iff]
  simp only [Complex.ofReal_one, one_smul]
  constructor
  · rintro ⟨u, hu, hw⟩
    refine ⟨u, hu, fun v ↦ ?_⟩
    have he := hw v
    rw [quotientSobolev_inner (G := G) D u v, hu, inner_add_left] at he
    change inner ℂ x (quotientSobolevInclusion (G := G) D v) + quotientDirichletForm D u v =
      inner ℂ f (quotientSobolevInclusion (G := G) D v) + inner ℂ x (quotientSobolevInclusion (G := G) D v) at he
    exact add_left_cancel (he.trans (add_comm _ _))
  · rintro ⟨u, hu, hw⟩
    refine ⟨u, hu, fun v ↦ ?_⟩
    rw [quotientSobolev_inner (G := G) D u v, hu, inner_add_left]
    change inner ℂ x (quotientSobolevInclusion (G := G) D v) + quotientDirichletForm D u v = _
    rw [hw v, add_comm]

end SelbergZeta
