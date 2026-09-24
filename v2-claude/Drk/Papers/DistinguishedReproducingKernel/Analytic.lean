import Drk.Papers.DistinguishedReproducingKernel.Closure
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.MeasureTheory.Function.L2Space

/-!
DRK §5 and the C4 derivation attempt.

Allowed presentations and their normalization are supplied by a realization,
independently of equality of their limits. The theorems below do not construct
that realization. The L² results concern the kernel component only: they do
not construct a whole-state action or select a measure from K.
-/

namespace Drk.DRK.Analytic

open Filter Topology MeasureTheory
open scoped InnerProductSpace

universe u v w

/-- A fixed family of normalized outputs for each presentation of an input. -/
structure Presentations (State : Type u) (Y : Type v) (I : Type w) where
  presentation : State → Type u
  nonempty : ∀ s, Nonempty (presentation s)
  value : (s : State) → presentation s → I → Y

namespace Presentations

variable {State : Type u} {Y : Type v} {I : Type w} [TopologicalSpace Y]
    (A : Presentations State Y I) (l : Filter I)

def StableAt (s : State) (y : Y) : Prop :=
  ∀ p : A.presentation s, Tendsto (A.value s p) l (𝓝 y)

variable [T2Space Y] [NeBot l]

theorem stable_unique {s : State} {x y : Y}
    (hx : A.StableAt l s x) (hy : A.StableAt l s y) : x = y := by
  obtain ⟨p⟩ := A.nonempty s
  exact tendsto_nhds_unique (hx p) (hy p)

theorem unequal_limits_exclude_stability {s : State} (p q : A.presentation s)
    {x y : Y} (hp : Tendsto (A.value s p) l (𝓝 x))
    (hq : Tendsto (A.value s q) l (𝓝 y)) (hne : x ≠ y) :
    ¬ ∃ z, A.StableAt l s z := by
  rintro ⟨z, hz⟩
  exact hne ((tendsto_nhds_unique hp (hz p)).trans
    (tendsto_nhds_unique hq (hz q)).symm)

omit [T2Space Y] [NeBot l] in
theorem missing_limit_excludes_stability {s : State} (p : A.presentation s)
    (hp : ¬ ∃ y, Tendsto (A.value s p) l (𝓝 y)) :
    ¬ ∃ y, A.StableAt l s y := by
  rintro ⟨y, hy⟩
  exact hp ⟨y, hy p⟩

end Presentations

section Closure

variable {Kernel : Type v} {State : Type u} {I : Type w} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]
    (A : Presentations State (Kernel × State) I) (l : Filter I)
    (P : ClosureProposal Kernel State)

/-- Explicit link to the same action, not evidence of intrinsic generation. -/
def Realizes : Prop :=
  ∀ s output, P.action s = some output ↔ A.StableAt l s output

theorem admitted_has_common_limit (h : Realizes A l P) (D : P.AdmittedDomain)
    {s : State} (hs : D.admitted s) : ∃ y, A.StableAt l s y := by
  obtain ⟨y, hy⟩ := D.wellDefined hs
  exact ⟨y, (h s y).mp hy⟩

theorem transition_has_common_exact_pair (h : Realizes A l P)
    (D : P.AdmittedDomain) {s t : State} (hst : D.Transition s t) :
    A.StableAt l s (P.kernel, t) ∧ D.admitted t :=
  ⟨(h s (P.kernel, t)).mp hst.2.1, hst.2.2⟩

theorem unstable_excludes_admission (h : Realizes A l P) (D : P.AdmittedDomain)
    {s : State} (hs : ¬ ∃ y, A.StableAt l s y) : ¬ D.admitted s :=
  fun hadm => hs (admitted_has_common_limit A l P h D hadm)

end Closure

section Integral

variable {X H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (J : H →ₗᵢ[ℂ] Lp ℂ 2 μ)

/-- A supplied isometric L² realization makes the reproducing integrand integrable. -/
theorem kernel_integrand_integrable (z w : X) :
    Integrable (fun a =>
      ⟪J (RKHS.kerFun H z 1) a, J (RKHS.kerFun H w 1) a⟫_ℂ) μ :=
  L2.integrable_inner _ _

/-- The same isometry gives exactly K, with no residual scalar normalization. -/
theorem integral_returns_kernel (z w : X) :
    (∫ a, ⟪J (RKHS.kerFun H z 1) a, J (RKHS.kerFun H w 1) a⟫_ℂ ∂μ) =
      RKHS.kernel H z w 1 := by
  change ⟪J (RKHS.kerFun H z 1), J (RKHS.kerFun H w 1)⟫_ℂ = _
  rw [J.inner_map_map, RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

end Integral

/-- Specialize to the Hilbert space constructed from K itself, rather than a chosen norm.
The isometric integral representation J and its measure still have to be supplied. -/
theorem generated_kernel_integral {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : Matrix X X (ℂ →L[ℂ] ℂ)) [Fact K.PosSemidef]
    (J : RKHS.OfKernel K →ₗᵢ[ℂ] Lp ℂ 2 μ) (z w : X) :
    (∫ a, ⟪J (RKHS.kerFun (RKHS.OfKernel K) z 1) a,
      J (RKHS.kerFun (RKHS.OfKernel K) w 1) a⟫_ℂ ∂μ) = K z w 1 := by
  rw [integral_returns_kernel J, RKHS.OfKernel.kernel_ofKernel]

end Drk.DRK.Analytic
