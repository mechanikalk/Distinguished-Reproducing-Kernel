import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Notation
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Holomorphic coordinates on a compact complex manifold

The maximum modulus principle forces any holomorphic map into a complex
normed vector space to be constant on a compact preconnected manifold.
This applies to the ball model of the complex hyperbolic plane and to
projective maps given in a single affine chart. Projective maps requiring
several charts may lack global holomorphic coordinates.

The domain here is a complex manifold. The statements impose no condition
on arbitrary encodings of finite sets of points.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open scoped Manifold

/-- The unit ball in the standard complex coordinates on ℂ². -/
abbrev ComplexBall := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 < 1}

/-- The first affine chart in the complex projective plane. -/
def affinePoint (z w : ℂ) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![1, z, w] (by
    intro h
    exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h 0))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [CompactSpace M] [PreconnectedSpace M]

/-- Holomorphicity into the ball is tested after the coordinate inclusion. -/
theorem ball_constant (f : M → ComplexBall)
    (hf : MDifferentiable I 𝓘(ℂ, ℂ × ℂ) (fun x => (f x).val)) (x y : M) :
    f x = f y :=
  Subtype.ext (hf.apply_eq_of_compactSpace x y)

/-- Both affine coordinates are required to be holomorphic on the entire domain. -/
theorem affine_chart_constant (z w : M → ℂ)
    (hz : MDifferentiable I 𝓘(ℂ, ℂ) z) (hw : MDifferentiable I 𝓘(ℂ, ℂ) w)
    (x y : M) : affinePoint (z x) (w x) = affinePoint (z y) (w y) := by
  rw [hz.apply_eq_of_compactSpace x y, hw.apply_eq_of_compactSpace x y]

variable [Nontrivial M]

theorem no_holomorphic_ball (f : M → ComplexBall)
    (hf : MDifferentiable I 𝓘(ℂ, ℂ × ℂ) (fun x => (f x).val)) :
    ¬ Function.Injective f := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact fun hi => hxy (hi (ball_constant f hf x y))

theorem no_holomorphic_chart (z w : M → ℂ)
    (hz : MDifferentiable I 𝓘(ℂ, ℂ) z) (hw : MDifferentiable I 𝓘(ℂ, ℂ) w) :
    ¬ Function.Injective (fun x => affinePoint (z x) (w x)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact fun hi => hxy (hi (affine_chart_constant z w hz hw x y))

/-- Even allowing all three entries to vary, a single nowhere-zero global
holomorphic vector of representatives cannot give an injective projective map. -/
theorem no_holomorphic_lift (v : M → Fin 3 → ℂ) (hn : ∀ x, v x ≠ 0)
    (hv : MDifferentiable I 𝓘(ℂ, Fin 3 → ℂ) v) :
    ¬ Function.Injective (fun x => Projectivization.mk ℂ (v x) (hn x)) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  intro hi
  apply hxy
  apply hi
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, by rw [one_smul]; exact hv.apply_eq_of_compactSpace y x⟩

#print axioms ball_constant
#print axioms affine_chart_constant
#print axioms no_holomorphic_ball
#print axioms no_holomorphic_chart
#print axioms no_holomorphic_lift

end CompactDualSpectrum.Seventy
