import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic

/-! The algebra behind PDF Lemma 4.3. Irreducibility and nontrivial action
are explicit. Applying this to the boundary requires identifying its scalar
readout as an equivariant linear map on this very representation. -/
namespace Particles.ScalarDescent

variable {G V : Type*} [AddCommGroup V] [Module ℂ V]

def IrreducibleAction (rho : G → V →ₗ[ℂ] V) : Prop :=
  ∀ W : Submodule ℂ V,
    (∀ g v, v ∈ W → rho g v ∈ W) → W = ⊥ ∨ W = ⊤

theorem invariant_scalar_vanishes (rho : G → V →ₗ[ℂ] V)
    (hirr : IrreducibleAction rho)
    (hnontrivial : ∃ g v, rho g v ≠ v)
    (f : V →ₗ[ℂ] ℂ) (hinv : ∀ g v, f (rho g v) = f v) : f = 0 := by
  have hk : ∀ g v, v ∈ LinearMap.ker f → rho g v ∈ LinearMap.ker f := by
    intro g v hv
    change f (rho g v) = 0
    rw [hinv]
    exact hv
  rcases hirr (LinearMap.ker f) hk with hbot | htop
  · have hi := LinearMap.ker_eq_bot.mp hbot
    obtain ⟨g,v,hv⟩ := hnontrivial
    exact (hv (hi (hinv g v))).elim
  · ext v
    have hmem : v ∈ LinearMap.ker f := by rw [htop]; trivial
    exact hmem

end Particles.ScalarDescent
