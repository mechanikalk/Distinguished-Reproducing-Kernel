import PrimeThreeDet
import PrimeThreeNormalize
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A 16-cycle needs at least four coordinates in the harmonic field

An exact orbit of length sixteen supplies a nonzero vector on which
the eighth power of the update is minus the identity. Split that vector
according to the two possible eigenvalues of the fourth power. The
determinant lemma on either nonzero eigenspace forces dimension ≥ 4.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.Direct (H)

variable {V : Type*} [AddCommGroup V] [Module H V] [FiniteDimensional H V]

private theorem on_eigenspace (A : Module.End H V) (x : V) (hx : x ≠ 0)
    (i : H) (hi : i^2 = -1) (he : (A^4) x = i • x) :
    4 ≤ Module.finrank H V := by
  let W := (A^4).eigenspace i
  have xmem : x ∈ W := Module.End.mem_eigenspace_iff.mpr he
  letI : Nontrivial W :=
    ⟨⟨⟨x,xmem⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩
  have stable : ∀ y ∈ W, A y ∈ W := by
    intro y hy
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hy, map_smul]
  have onW (y : W) : (A.restrict stable ^ 4) y = i • y := by
    rw [Module.End.pow_restrict 4 stable]
    exact Subtype.ext (Module.End.mem_eigenspace_iff.mp y.property)
  exact (det_four hi two_ne_zero H_sixteen (A.restrict stable) onW).trans W.finrank_le

theorem sixteen_dimension (A : Module.End H V) (x : V)
    (h16 : (A^16) x = x) (h8 : (A^8) x ≠ x) : 4 ≤ Module.finrank H V := by
  let i : H := ⟨Complex.I, by
    apply Direct.H_root (m := 1) (by decide)
    exact Complex.I_pow_four⟩
  have hi : i^2 = -1 := by
    apply Subtype.ext
    change Complex.I ^ 2 = -1
    exact Complex.I_sq
  let w := (A^8) x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr h8
  have hw8 : (A^8) w = -w := by
    unfold w
    rw [map_sub, ← Module.End.mul_apply, ← pow_add, show 8+8 = (16 : ℕ) by decide,
      h16, neg_sub]
  by_cases h : (A^4) w + i • w = 0
  · apply on_eigenspace A w hw (-i) (by rw [neg_sq, hi])
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  · apply on_eigenspace A _ h i hi
    rw [map_add, map_smul, ← Module.End.mul_apply, ← pow_add,
      show 4+4 = (8 : ℕ) by decide, hw8, smul_add, smul_smul, ← sq, hi,
      neg_one_smul, add_comm]

/-- Passing to projective representatives leaves the same dimension bound.
Restrict to the eigenspace of A¹⁶ through x. There A¹⁶ is a scalar on the
entire space and the two-dimensional and three-dimensional normalizations
apply without needing any condition on A off the orbit. -/
theorem projective_dimension (A : Module.End H V) (x : V) (c : H) (hc : c ≠ 0)
    (h16 : (A^16) x = c • x) (h8 : ∀ a : H, (A^8) x ≠ a • x) :
    4 ≤ Module.finrank H V := by
  by_contra! hsmall
  let W := (A^16).eigenspace c
  let y : W := ⟨x, Module.End.mem_eigenspace_iff.mpr h16⟩
  have hd : Module.finrank H W ≤ 3 := W.finrank_le.trans (by omega)
  have stable : ∀ z ∈ W, A z ∈ W := by
    intro z hz
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.mp hz, map_smul]
  have he : A.restrict stable ^ 16 = c • (1 : Module.End H W) := by
    apply LinearMap.ext
    intro z
    rw [Module.End.pow_restrict 16 stable]
    exact Subtype.ext (Module.End.mem_eigenspace_iff.mp z.property)
  have hmove (a : H) : (A.restrict stable ^ 8) y ≠ a • y := by
    rw [Module.End.pow_restrict 8 stable]
    exact fun h => h8 a (congrArg Subtype.val h)
  obtain ⟨T,v,hv,hm⟩ := normalize_projective two_ne_zero hd (A.restrict stable)
    c hc he y hmove
  exact (by decide : ¬ 4 ≤ (3:ℕ)) ((sixteen_dimension T v hv hm).trans hd)

#print axioms sixteen_dimension
#print axioms projective_dimension

end CompactDualSpectrum.Three
