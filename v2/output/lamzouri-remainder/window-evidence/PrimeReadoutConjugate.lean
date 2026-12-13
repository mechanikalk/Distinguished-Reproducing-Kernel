import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Conjugacy of a primitive odd-order phase and its square

The two phases have the same cyclotomic minimal polynomial over ℚ.
Their Galois conjugacy in the algebraic numbers extends to a field
automorphism of ℂ by fixing a transcendence basis. This argument is
algebraic and imposes no compatibility with the complex topology.
-/

namespace CompactDualSpectrum.Readout

open Polynomial

/-- Extend a field automorphism along an embedding into ℂ. Choose a transcendence
basis, act on coefficients of its polynomial ring, then extend to its algebraic
closure. No continuity of the extension is asserted. -/
private theorem extend_automorphism {K : Type*} [Field K] [Algebra K ℂ] (e : K ≃+* K) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (e x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  let R := Algebra.adjoin K (Set.range ((↑) : s → ℂ))
  letI : IsAlgClosure R ℂ := ⟨inferInstance, hs.isAlgebraic⟩
  let f : MvPolynomial s K ≃ₐ[K] R := hs.1.aevalEquiv
  let g : R ≃+* R :=
    (f.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s e)).trans f.toRingEquiv
  have hg (x : K) : g (algebraMap K R x) = algebraMap K R (e x) := by
    change f (MvPolynomial.mapEquiv s e (f.symm (algebraMap K R x))) = _
    rw [f.symm.commutes, MvPolynomial.mapEquiv_apply, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, f.commutes]
    rfl
  let τ := IsAlgClosure.equivOfEquiv ℂ ℂ g
  let σ : ℂ ≃ₐ[ℚ] ℂ := { τ with commutes' := by intro q; simp }
  refine ⟨σ, fun x => ?_⟩
  change τ (algebraMap K ℂ x) = _
  rw [IsScalarTower.algebraMap_apply K R ℂ x, IsScalarTower.algebraMap_apply K R ℂ (e x)]
  exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ g _).trans (congrArg (algebraMap R ℂ) (hg x))

theorem conjugate_square {n : ℕ} (hn : Odd n) {ζ : ℂ} (hz : IsPrimitiveRoot ζ n) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ ζ = ζ^2 := by
  let L := algebraicClosure ℚ ℂ
  letI : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  have hint : IsIntegral ℚ ζ := (hz.isIntegral hn.pos).tower_top
  let a : L := ⟨ζ, mem_algebraicClosure_iff.mpr hint.isAlgebraic⟩
  have ha : IsPrimitiveRoot a n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have ha2 := ha.pow_of_coprime 2 (Nat.coprime_two_left.mpr hn)
  have hm : minpoly ℚ (a^2) = minpoly ℚ a :=
    (cyclotomic_eq_minpoly_rat ha2 hn.pos).symm.trans (cyclotomic_eq_minpoly_rat ha hn.pos)
  obtain ⟨e, he⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp hm
  change e a = a^2 at he
  obtain ⟨σ, hσ⟩ := extend_automorphism e.toRingEquiv
  refine ⟨σ, ?_⟩
  have h : σ (algebraMap L ℂ a) = algebraMap L ℂ (e a) := hσ a
  rw [he, map_pow] at h
  exact h

#print axioms conjugate_square

end CompactDualSpectrum.Readout
