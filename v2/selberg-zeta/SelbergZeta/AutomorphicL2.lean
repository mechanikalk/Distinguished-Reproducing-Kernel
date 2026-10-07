import SelbergZeta.Unfolding
import SelbergZeta.L2KernelCompact

/-!
The scalar automorphic Hilbert space on the actual orbit quotient of a group
action. Its measure is constructed from a fundamental domain and proved
independent of that domain. Pullback to the domain is a linear isometry.
The action and a measure-theoretic fundamental domain are supplied; existence
of the geometric hyperbolic quotient and vector-valued automorphy remain separate.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def orbitMeasure (μ : Measure X) (D : Set X) : Measure (Quotient (MulAction.orbitRel G X)) :=
  (μ.restrict D).map (Quotient.mk (MulAction.orbitRel G X))

def automorphicL2 (μ : Measure X) (D : Set X) := Lp ℂ 2 (orbitMeasure (G := G) μ D)

theorem quotient_projection_measurePreserving (μ : Measure X) (D : Set X) :
    MeasurePreserving (Quotient.mk (MulAction.orbitRel G X))
      (μ.restrict D) (orbitMeasure (G := G) μ D) :=
  ⟨measurable_quotient_mk'', rfl⟩

/-- The canonical realization of quotient L² functions on a domain. -/
def automorphicPullback (μ : Measure X) (D : Set X) :
    Lp ℂ 2 (orbitMeasure (G := G) μ D) →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict D) :=
  Lp.compMeasurePreservingₗᵢ ℂ (Quotient.mk (MulAction.orbitRel G X))
    (quotient_projection_measurePreserving μ D)

theorem automorphicPullback_inner (μ : Measure X) (D : Set X)
    (f g : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    inner ℂ (automorphicPullback μ D f) (automorphicPullback μ D g) = inner ℂ f g :=
  (automorphicPullback μ D).inner_map_map f g

theorem automorphicPullback_apply_ae (μ : Measure X) (D : Set X)
    (f : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    automorphicPullback μ D f =ᵐ[μ.restrict D]
      fun x ↦ f (Quotient.mk (MulAction.orbitRel G X) x) :=
  Lp.coeFn_compMeasurePreserving f (quotient_projection_measurePreserving μ D)

omit [MeasurableSpace X] in
theorem quotient_lift_invariant (F : Quotient (MulAction.orbitRel G X) → ℂ)
    (g : G) (x : X) :
    F (Quotient.mk _ (g • x)) = F (Quotient.mk _ x) := by
  congr 1
  apply Quotient.sound
  exact ⟨g, rfl⟩

variable [Countable G] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- The quotient measure is independent of the choice of fundamental domain. -/
theorem orbitMeasure_independent {D D' : Set X}
    (hD : IsFundamentalDomain G D μ) (hD' : IsFundamentalDomain G D' μ) :
    orbitMeasure (G := G) μ D = orbitMeasure (G := G) μ D' :=
  hD.quotientMeasure_eq μ hD'

/-- Scalar periodization descends to a well-defined kernel on the orbit quotient. -/
def quotientPeriodizedKernel (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k) :
    Quotient (MulAction.orbitRel G X) → Quotient (MulAction.orbitRel G X) → ℂ :=
  Quotient.lift₂ (periodizedKernel (G := G) k) (by
    intro a b c d hab hcd
    obtain ⟨g, rfl⟩ := hab
    obtain ⟨h, rfl⟩ := hcd
    rw [periodizedKernel_left_invariant hk, periodizedKernel_right_invariant])

omit [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X] in
theorem quotientPeriodizedKernel_mk (k : X → X → ℂ)
    (hk : IsPointPairInvariant (G := G) k) (x y : X) :
    quotientPeriodizedKernel k hk (Quotient.mk _ x) (Quotient.mk _ y) =
      periodizedKernel (G := G) k x y := rfl

end SelbergZeta
