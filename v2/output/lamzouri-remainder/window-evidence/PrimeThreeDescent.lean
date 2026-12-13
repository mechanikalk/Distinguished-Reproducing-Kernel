import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Descent of projective relations on finitely many vectors

The input vectors have coordinates in a subfield of the complex numbers.
Apply a single linear functional over that subfield to all output entries.
For projective relations, choose it outside the finitely many hyperplanes
that would kill a scale factor. For exact relations, fixing one suffices
and the family can be infinite. Neither construction requires the resulting
map to be invertible.
-/

noncomputable section
namespace CompactDualSpectrum.Three

variable (K : Subfield ℂ) {d : ℕ} {ι : Type*}

/-- Include each coordinate into the complex field. -/
def embed (v : Fin d → K) : Fin d → ℂ := fun j => (v j : ℂ)

private def project (T : Module.End ℂ (Fin d → ℂ)) (p : Module.Dual K ℂ) :
    Module.End K (Fin d → K) :=
  (p.compLeft (Fin d)).comp ((T.restrictScalars K).comp ((Algebra.linearMap K ℂ).compLeft (Fin d)))

private theorem project_apply (T : Module.End ℂ (Fin d → ℂ)) (p : Module.Dual K ℂ)
    (x y : Fin d → K) (s : ℂ) (h : T (embed K x) = s • embed K y) :
    project K T p x = p s • y := by
  funext j
  change p (T (embed K x) j) = p s * y j
  rw [h, Pi.smul_apply, smul_eq_mul, embed, mul_comm, ← smul_eq_mul, ← Subfield.smul_def,
    map_smul, smul_eq_mul, mul_comm]

/-- A finite family of projective relations descends to the coordinate field.
All the rescaling factors stay nonzero. -/
theorem descend [Finite ι] (v : ι → Fin d → K) (f : ι → ι)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ T (embed K (v i)) = s • embed K (v (f i))) :
    ∃ A : Module.End K (Fin d → K), ∀ i, ∃ s : K, s ≠ 0 ∧ A (v i) = s • v (f i) := by
  choose s hs h using step
  obtain ⟨p, hp⟩ : ∃ p : Module.Dual K ℂ, ∀ i, p (s i) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero s hs
  exact ⟨project K T p, fun i => ⟨p (s i), hp i, project_apply K T p _ _ _ (h i)⟩⟩

/-- Exact linear relations descend for families of arbitrary cardinality. -/
theorem descend_exact (v : ι → Fin d → K) (f : ι → ι)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ i, T (embed K (v i)) = embed K (v (f i))) :
    ∃ A : Module.End K (Fin d → K), ∀ i, A (v i) = v (f i) := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : ℂ) ≠ 0)
  refine ⟨project K T p, fun i => ?_⟩
  have h := project_apply K T p (v i) (v (f i)) 1 (by rw [one_smul, step i])
  rwa [hp, one_smul] at h

#print axioms descend
#print axioms descend_exact

end CompactDualSpectrum.Three
