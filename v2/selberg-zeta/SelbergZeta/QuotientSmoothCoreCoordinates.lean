import SelbergZeta.QuotientSmoothCore
import SelbergZeta.QuotientSobolevInjective

/-! Coordinate identities on an arbitrary smooth quotient core. These
identities can be specialized to restricted core elements without unfolding
their membership proofs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

theorem quotientSmoothCore_value_ae (D : Set ℍ) (q : quotientSmoothCore (G := G) D) :
    quotientEnergyValueOnDomain (G := G) D (quotientSmoothCoreInclusion (G := G) D q).1
      =ᵐ[volume.restrict D] fun z ↦ q.1 (Quotient.mk _ z) := by
  have he := (quotient_projection_measurePreserving (G := G) volume D).quasiMeasurePreserving.ae
    q.2.2.1.coeFn_toLp
  exact (automorphicPullback_apply_ae (G := G) volume D (q.2.2.1.toLp q.1)).trans he

theorem quotientSmoothCore_gradient_ae (D : Set ℍ) (q : quotientSmoothCore (G := G) D)
    (i : Fin 2) :
    quotientEnergyGradientComponent (G := G) D i (quotientSmoothCoreInclusion (G := G) D q).1
      =ᵐ[volume.restrict D] quotientFrameDerivative (G := G) q.1 (quotientFrameAxis i) := by
  fin_cases i
  · exact q.2.2.2.1.coeFn_toLp
  · exact q.2.2.2.2.coeFn_toLp

end SelbergZeta
