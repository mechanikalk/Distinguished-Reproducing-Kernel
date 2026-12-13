import PrimeThreeBounds
import PrimeThreeOddField
import PrimeThreeProjective
import PrimeThreeRational
import PrimeDirectEight

/-!
# Projective doubling on three odd-period coordinates

An odd-period cyclotomic field retains the degree-four obstruction for
an eight-cycle. This applies directly to the exact third-root encoding,
even with complex matrix entries and an arbitrary scale at each point.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint finite_curve)
open CompactDualSpectrum.Direct (F F_zero jump eight_return four_not_return)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Finite P256.E.Point := finite_curve

theorem no_projective_eight {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hirr : Irreducible (Polynomial.cyclotomic 8 K)) (hd : Module.finrank K V ≤ 3)
    (A : Module.End K V) (x : V) (c : K) (hc : c ≠ 0)
    (h8 : (A^8) x = c • x) (h4 : ∀ a : K, (A^4) x ≠ a • x) : False := by
  let W := (A^8).eigenspace c
  let y : W := ⟨x, Module.End.mem_eigenspace_iff.mpr h8⟩
  have stable : ∀ z ∈ W, A z ∈ W := by
    intro z hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hz, map_smul]
  have he : A.restrict stable ^ 8 = c • (1 : Module.End K W) := by
    apply LinearMap.ext
    intro z
    rw [Module.End.pow_restrict 8 stable]
    exact Subtype.ext (Module.End.mem_eigenspace_iff.mp z.property)
  have hmove (a : K) : (A.restrict stable ^ 4) y ≠ a • y := by
    rw [Module.End.pow_restrict 4 stable]
    exact fun h => h4 a (congrArg Subtype.val h)
  have hd' := W.finrank_le.trans hd
  obtain ⟨T,v,hv,hm⟩ := normalize_projective_eight two_ne_zero hd' (A.restrict stable)
    c hc he y hmove
  exact hm (field_eight hirr hd' T v hv)

/-- No injective projective triple in a common odd cyclotomic field
intertwines doubling with a single complex matrix. -/
theorem odd_no_projective_doubling {m : ℕ} {z : ℂ}
    (hm : Odd m) (hz : IsPrimitiveRoot z m)
    (v : P256.E.Point → Fin 3 → ℂ) (hv : ∀ P j, v P j ∈ oddField z)
    (hn : ∀ P, v P ≠ 0) (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin 3 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P) := by
  intro step
  have obstruction (f : P256.E.Point → P256.E.Point) (n : ℕ)
      (hstep : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v (f P))
      (h0 : f^[n] 0 = 0) (h8 : (f^[n])^[8] basePoint = basePoint)
      (h4 : (f^[n])^[4] basePoint ≠ basePoint) : False := by
    have iter := scale_iterate (K := ℂ) v f T hstep n
    obtain ⟨B,y,c,hc,hr,hmv,_⟩ := descended_cycle (oddField z) v hv hn sep (f^[n]) 0 h0
      basePoint 8 4 h8 h4 (T^n) iter
    exact no_projective_eight (odd_irreducible hm hz) (by simp) B y c hc hr hmv
  exact obstruction (fun Q => (2 : ℕ) • Q) jump step F_zero eight_return four_not_return

theorem projective_third_field (P : P256.E.Point) (j : Fin 3) :
    projectiveVector P j ∈ oddField ω := by
  have hw : ω ∈ oddField ω := IntermediateField.mem_adjoin_simple_self ℚ ω
  rw [projective_exact]
  exact (oddField ω).add_mem (by simp) ((oddField ω).mul_mem (by simp) hw)

theorem no_projective_doubling (T : Module.End ℂ (Fin 3 → ℂ)) :
    ¬ ∀ P : P256.E.Point, ∃ s : ℂ, s ≠ 0 ∧
      T (projectiveVector P) = s • projectiveVector ((2 : ℕ) • P) :=
  odd_no_projective_doubling (by decide : Odd 3) omega_primitive projectiveVector
    projective_third_field projective_nonzero projective_separates T

#print axioms no_projective_eight
#print axioms odd_no_projective_doubling
#print axioms projective_third_field
#print axioms no_projective_doubling

end CompactDualSpectrum.Three
