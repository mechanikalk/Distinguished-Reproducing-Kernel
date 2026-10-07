import SelbergZeta.AutomorphicL2
import SelbergZeta.HyperbolicGreen
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
The scalar quotient energy completion, constructed from actual smooth functions
on the orbit quotient. The two gradient components are the hyperbolic frame
derivatives `y ∂x` and `y ∂y`; their L² norms use hyperbolic area on the domain.
Smoothness is required only on the open upper half-plane, not across its ideal
boundary. Side identifications are enforced by starting with functions on the
orbit quotient before completing.

The completion is a closed subspace of the value-and-gradient Hilbert space.
Its map to quotient L² is contractive. Injectivity, density in quotient L²,
compactness for cocompact actions, and elliptic regularity are further theorems;
none of them is assumed or asserted in this file.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set UpperHalfPlane
open scoped InnerProductSpace ContDiff

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ]

def quotientLiftCoordinates (q : Quotient (MulAction.orbitRel G ℍ) → ℂ) : ℂ → ℂ :=
  fun z ↦ q (Quotient.mk _ (UpperHalfPlane.ofComplex z))

def quotientFrameDerivative (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (e : ℂ) (z : ℍ) : ℂ :=
  z.im • fderiv ℝ (quotientLiftCoordinates q) (z : ℂ) e

/-- Value, horizontal frame derivative, and vertical frame derivative. -/
@[reducible]
def quotientEnergyJet (D : Set ℍ) :=
  WithLp 2 (Lp ℂ 2 (orbitMeasure (G := G) volume D) ×
    WithLp 2 (Lp ℂ 2 (volume.restrict D) × Lp ℂ 2 (volume.restrict D)))

def quotientSmoothJet (D : Set ℍ)
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : MemLp q 2 (orbitMeasure volume D))
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)) :
    quotientEnergyJet (G := G) D :=
  WithLp.toLp 2 (hq.toLp q,
    WithLp.toLp 2 (hx.toLp (quotientFrameDerivative q 1),
      hy.toLp (quotientFrameDerivative q Complex.I)))

def quotientSmoothJets (D : Set ℍ) : Set (quotientEnergyJet (G := G) D) :=
  {v | ∃ (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
      (hq : MemLp q 2 (orbitMeasure volume D))
      (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
      (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D)),
    ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {z : ℂ | 0 < z.im} ∧
      v = quotientSmoothJet D q hq hx hy}

/-- Completion in the sum of the squared value and hyperbolic gradient norms. -/
@[reducible]
def quotientSobolev (D : Set ℍ) : Submodule ℂ (quotientEnergyJet (G := G) D) :=
  (Submodule.span ℂ (quotientSmoothJets (G := G) D)).topologicalClosure

instance quotientSobolev_completeSpace (D : Set ℍ) :
    CompleteSpace (quotientSobolev (G := G) D) :=
  inferInstanceAs (CompleteSpace
    (Submodule.span ℂ (quotientSmoothJets (G := G) D)).topologicalClosure)

theorem quotientSobolev_isClosed (D : Set ℍ) :
    IsClosed (quotientSobolev (G := G) D : Set (quotientEnergyJet (G := G) D)) :=
  isClosed_closure

def quotientSobolevInclusion (D : Set ℍ) :
    quotientSobolev (G := G) D →L[ℂ] Lp ℂ 2 (orbitMeasure (G := G) volume D) :=
  (WithLp.fstL 2 ℂ _ _).comp (quotientSobolev D).subtypeL

def quotientSobolevGradient (D : Set ℍ) :
    quotientSobolev (G := G) D →L[ℂ]
      WithLp 2 (Lp ℂ 2 (volume.restrict D) × Lp ℂ 2 (volume.restrict D)) :=
  (WithLp.sndL 2 ℂ _ _).comp (quotientSobolev D).subtypeL

theorem quotientSobolev_norm_sq (D : Set ℍ) (u : quotientSobolev (G := G) D) :
    ‖u‖ ^ 2 = ‖quotientSobolevInclusion D u‖ ^ 2 + ‖quotientSobolevGradient D u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.1

theorem quotientSobolevInclusion_contracts (D : Set ℍ)
    (u : quotientSobolev (G := G) D) : ‖quotientSobolevInclusion D u‖ ≤ ‖u‖ := by
  have h := quotientSobolev_norm_sq D u
  nlinarith [sq_nonneg ‖quotientSobolevGradient D u‖, norm_nonneg u,
    norm_nonneg (quotientSobolevInclusion D u)]

theorem quotientSobolevGradient_contracts (D : Set ℍ)
    (u : quotientSobolev (G := G) D) : ‖quotientSobolevGradient D u‖ ≤ ‖u‖ := by
  have h := quotientSobolev_norm_sq D u
  nlinarith [sq_nonneg ‖quotientSobolevInclusion D u‖, norm_nonneg u,
    norm_nonneg (quotientSobolevGradient D u)]

theorem quotientSobolev_inner (D : Set ℍ) (u v : quotientSobolev (G := G) D) :
    inner ℂ u v =
      inner ℂ (quotientSobolevInclusion D u) (quotientSobolevInclusion D v) +
      inner ℂ (quotientSobolevGradient D u) (quotientSobolevGradient D v) :=
  WithLp.prod_inner_apply u.1 v.1

theorem quotientSmoothJet_mem (D : Set ℍ)
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : MemLp q 2 (orbitMeasure volume D))
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D))
    (hs : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {z : ℂ | 0 < z.im}) :
    quotientSmoothJet D q hq hx hy ∈ quotientSobolev D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q, hq, hx, hy, hs, rfl⟩)

/-- The completion retains the actual orbit-quotient value on every smooth jet. -/
theorem quotientSmoothJet_value (D : Set ℍ)
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : MemLp q 2 (orbitMeasure volume D))
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D))
    (hs : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {z : ℂ | 0 < z.im}) :
    quotientSobolevInclusion D ⟨quotientSmoothJet D q hq hx hy,
      quotientSmoothJet_mem D q hq hx hy hs⟩ = hq.toLp q := rfl

/-- Smooth core values satisfy the automorphy law, including at identified sides. -/
theorem quotientLiftCoordinates_invariant
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ) (g : G) (z : ℍ) :
    quotientLiftCoordinates q (g • z : ℍ) = quotientLiftCoordinates q z := by
  simp only [quotientLiftCoordinates, UpperHalfPlane.ofComplex_apply]
  exact quotient_lift_invariant q g z

/-- The resulting Dirichlet form is the inner product of the two actual frame gradients. -/
def quotientDirichletForm (D : Set ℍ) (u v : quotientSobolev (G := G) D) : ℂ :=
  inner ℂ (quotientSobolevGradient D u) (quotientSobolevGradient D v)

theorem quotientDirichletForm_nonnegative (D : Set ℍ) (u : quotientSobolev (G := G) D) :
    0 ≤ (quotientDirichletForm D u u).re := by
  change 0 ≤ RCLike.re (inner ℂ (quotientSobolevGradient D u) (quotientSobolevGradient D u))
  exact inner_self_nonneg

/-- Every element is approximated in the value-and-gradient norm by finite
linear combinations of smooth automorphic jets. -/
theorem quotientSobolev_approximation (D : Set ℍ) (u : quotientSobolev (G := G) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Submodule.span ℂ (quotientSmoothJets (G := G) D), ‖u.1 - v‖ < ε := by
  have hu : u.1 ∈ closure (Submodule.span ℂ (quotientSmoothJets (G := G) D) :
      Set (quotientEnergyJet (G := G) D)) := u.2
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨v, hv, by simpa only [dist_eq_norm] using hd⟩

/-- On the smooth core, the gradient coordinates are the actual hyperbolic
frame derivatives almost everywhere on the fundamental domain. -/
theorem quotientSmoothJet_gradient_ae (D : Set ℍ)
    (q : Quotient (MulAction.orbitRel G ℍ) → ℂ)
    (hq : MemLp q 2 (orbitMeasure volume D))
    (hx : MemLp (quotientFrameDerivative q 1) 2 (volume.restrict D))
    (hy : MemLp (quotientFrameDerivative q Complex.I) 2 (volume.restrict D))
    (hs : ContDiffOn ℝ ∞ (quotientLiftCoordinates q) {z : ℂ | 0 < z.im}) :
    let u : quotientSobolev (G := G) D := ⟨quotientSmoothJet D q hq hx hy,
      quotientSmoothJet_mem D q hq hx hy hs⟩
    ((quotientSobolevGradient D u).fst =ᵐ[volume.restrict D] quotientFrameDerivative q 1) ∧
      ((quotientSobolevGradient D u).snd =ᵐ[volume.restrict D] quotientFrameDerivative q Complex.I) :=
  ⟨hx.coeFn_toLp, hy.coeFn_toLp⟩

end SelbergZeta
