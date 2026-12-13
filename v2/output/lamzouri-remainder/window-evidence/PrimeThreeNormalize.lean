import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Normalizing projective eighth and sixteenth powers in dimensions at most three

If x and Aⁿx lie on distinct lines, they are linearly independent.
In dimension two they give a basis in which det(Aⁿ) = −c. In dimension
three det(A)^(2n) = c³ supplies a scalar normalizing A whenever there
are natural j and k satisfying 3j + 1 = k(2n).
-/

namespace CompactDualSpectrum.Three

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem det_pair (B : Module.End K V) (x : V) (c : K)
    (hi : LinearIndependent K ![B x, x]) (hd : Module.finrank K V = 2)
    (hb : B (B x) = c • x) : LinearMap.det B = -c := by
  have hcard : Fintype.card (Fin 2) = Module.finrank K V := by rw [Fintype.card_fin, hd]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have he : ⇑b = ![B x, x] := coe_basisOfLinearIndependentOfCardEqFinrank hi hcard
  have h0 : B (b 0) = c • b 1 := by rw [he]; exact hb
  have h1 : B (b 1) = b 0 := by rw [he]; rfl
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h0, h1, Module.Basis.repr_self]

/-- In dimension two, a rescaled square of A has n-th power −I. -/
private theorem normalize_two {n : ℕ} (hne : (2 : K) ≠ 0) (hd : Module.finrank K V = 2)
    (A : Module.End K V) (c : K) (hc : c ≠ 0)
    (hfull : A^(2*n) = c • (1 : Module.End K V))
    (x : V) (hx : x ≠ 0) (hi : LinearIndependent K ![(A^n) x, x]) :
    ∃ T : Module.End K V, (T^(2*n)) x = x ∧ (T^n) x ≠ x := by
  have hdet : (LinearMap.det A)^n = -c := by
    rw [← map_pow]
    apply det_pair (A^n) x c hi hd
    rw [← Module.End.mul_apply, ← pow_add, ← two_mul, hfull,
      LinearMap.smul_apply, Module.End.one_apply]
  let T := (LinearMap.det A)⁻¹ • A^2
  have hhalf : T^n = -1 := by
    unfold T
    rw [smul_pow, ← pow_mul, hfull, inv_pow, hdet,
      smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul]
  refine ⟨T, ?_, ?_⟩
  · rw [Nat.mul_comm 2 n, pow_mul, hhalf, neg_sq, one_pow, Module.End.one_apply]
  · rw [hhalf, LinearMap.neg_apply, Module.End.one_apply]
    intro he
    have hz : (2:K) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
    exact (smul_ne_zero hne hx) hz

/-- In dimension three, the normalizing factor is det(A)^j / c^k. -/
private theorem normalize_three {n j k : ℕ} (hjk : 3*j + 1 = k*(2*n))
    (hd : Module.finrank K V = 3) (A : Module.End K V)
    (c : K) (hc : c ≠ 0) (hfull : A^(2*n) = c • (1 : Module.End K V))
    (x : V) (hhalf : ∀ a : K, (A^n) x ≠ a • x) :
    ∃ T : Module.End K V, (T^(2*n)) x = x ∧ (T^n) x ≠ x := by
  have hdet : (LinearMap.det A)^(2*n) = c^3 := by
    rw [← map_pow, hfull, LinearMap.det_smul, map_one, mul_one, hd]
  let b := (LinearMap.det A)^j / c^k
  have hb : b^(2*n) * c = 1 := by
    unfold b
    rw [div_pow, ← pow_mul, Nat.mul_comm j (2*n), pow_mul, hdet, div_mul_eq_mul_div,
      ← pow_mul, ← pow_succ, hjk, ← pow_mul, div_self (pow_ne_zero _ hc)]
  have hb0 : b ≠ 0 := by
    intro he
    have hn : 2*n ≠ 0 := by intro h; simp [h] at hjk
    rw [he, zero_pow hn, zero_mul] at hb
    exact zero_ne_one hb
  refine ⟨b • A, ?_, ?_⟩
  · rw [smul_pow, hfull, smul_smul, hb, one_smul, Module.End.one_apply]
  · rw [smul_pow, LinearMap.smul_apply]
    intro he
    apply hhalf ((b^n)⁻¹)
    exact (inv_smul_eq_iff₀ (pow_ne_zero _ hb0)).mpr he.symm |>.symm

private theorem normalize_even [FiniteDimensional K V] {n j k : ℕ}
    (hjk : 3*j + 1 = k*(2*n)) (hne : (2 : K) ≠ 0) (hd : Module.finrank K V ≤ 3)
    (A : Module.End K V) (c : K) (hc : c ≠ 0)
    (hfull : A^(2*n) = c • (1 : Module.End K V))
    (x : V) (hhalf : ∀ a : K, (A^n) x ≠ a • x) :
    ∃ (T : Module.End K V) (v : V), (T^(2*n)) v = v ∧ (T^n) v ≠ v := by
  have hx : x ≠ 0 := by
    intro he
    apply hhalf 0
    rw [he, map_zero, smul_zero]
  have hi : LinearIndependent K ![(A^n) x, x] :=
    linearIndependent_fin2.mpr ⟨hx, fun a => (hhalf a).symm⟩
  have hlow := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hlow
  rcases show Module.finrank K V = 2 ∨ Module.finrank K V = 3 by omega with h | h
  · obtain ⟨T, ht⟩ := normalize_two hne h A c hc hfull x hx hi
    exact ⟨T, x, ht⟩
  · obtain ⟨T, ht⟩ := normalize_three hjk h A c hc hfull x hhalf
    exact ⟨T, x, ht⟩

/-- A period eight up to scale yields a genuine period eight on a vector. -/
theorem normalize_projective_eight [FiniteDimensional K V] (hne : (2 : K) ≠ 0)
    (hd : Module.finrank K V ≤ 3) (A : Module.End K V) (c : K) (hc : c ≠ 0)
    (h8 : A^8 = c • (1 : Module.End K V))
    (x : V) (h4 : ∀ a : K, (A^4) x ≠ a • x) :
    ∃ (T : Module.End K V) (v : V), (T^8) v = v ∧ (T^4) v ≠ v :=
  normalize_even (n := 4) (j := 5) (k := 2) rfl hne hd A c hc h8 x h4

/-- A period sixteen up to scale yields a genuine period sixteen on a vector.
The witness lies in the original space. -/
theorem normalize_projective [FiniteDimensional K V] (hne : (2 : K) ≠ 0) (hd : Module.finrank K V ≤ 3)
    (A : Module.End K V) (c : K) (hc : c ≠ 0)
    (h16 : A^16 = c • (1 : Module.End K V))
    (x : V) (h8 : ∀ a : K, (A^8) x ≠ a • x) :
    ∃ (T : Module.End K V) (v : V), (T^16) v = v ∧ (T^8) v ≠ v :=
  normalize_even (n := 8) (j := 5) (k := 1) rfl hne hd A c hc h16 x h8

#print axioms normalize_projective_eight
#print axioms normalize_projective

end CompactDualSpectrum.Three
