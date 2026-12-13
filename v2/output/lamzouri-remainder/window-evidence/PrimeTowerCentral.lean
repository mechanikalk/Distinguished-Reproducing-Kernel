import PrimeTowerOrbit

/-!
# Commuting lifts in the principal orbit

The model is cyclic, hence its centralizer consists of linear polynomials
in the model. Within the fixed trace, determinant and residual frame only
the upper right entry can vary, by a digit killed by three.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Tower

variable {r : ℕ}

private theorem central_unit {x : R r} (h : red r x ≠ 0) : IsUnit x := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast] at h
  exact (ZMod.isUnit_iff_coprime a _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (mt (ZMod.natCast_eq_zero_iff a 3).mpr h)).symm.pow_right _)

theorem central_matrix (a b : R r) :
    a • (1 : Mat r) + b • model r = !![a+b,-b;3*b,a-2*b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model] <;> ring

theorem model_centralizer (M : Mat r) :
    M * model r = model r * M ↔ ∃ a b : R r, M = a • (1 : Mat r) + b • model r := by
  constructor
  · intro h
    have hc := congrArg (fun X : Mat r => X 0 0) h
    have hd := congrArg (fun X : Mat r => X 0 1) h
    simp [model, Matrix.mul_apply, Fin.sum_univ_two] at hc hd
    refine ⟨M 0 0 + M 0 1,-M 0 1,?_⟩
    rw [central_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hc
    · linear_combination hd
  · rintro ⟨a,b,rfl⟩
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, one_mul, mul_one]

private theorem central_digit_matrix {a b : R r}
    (ha : 2*a = b-1) (hb : 3*(b-1) = 0) :
    a • (1 : Mat r) + b • model r = !![1,-1-(b-1);3,-2] := by
  have hu : IsUnit (2 : R r) := central_unit (by rw [map_ofNat]; decide)
  have he : a = 1-b := by
    apply hu.mul_left_cancel
    linear_combination ha + hb
  rw [central_matrix, he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · linear_combination hb
  · linear_combination -hb

private theorem digit_valid (d : R r) (hk : 3*d = 0) (hd : red r d = 0) :
    let M : Mat r := !![1,-1-d;3,-2]
    M * model r = model r * M ∧ M.trace = -1 ∧ M.det = 1 ∧
      (red r).mapMatrix M = turn := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · apply (model_centralizer _).mpr
    refine ⟨-d,1+d,?_⟩
    rw [central_digit_matrix (by linear_combination -hk) (by linear_combination hk)]
    simp
  · simp [Matrix.trace_fin_two]
    ring
  · simp [Matrix.det_fin_two]
    linear_combination hk
  · change (Matrix.of _ : Mat r).map (red r) = turn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn,hd,map_ofNat] <;> decide

theorem central_iff (M : Mat r) :
    (M * model r = model r * M ∧ M.trace = -1 ∧ M.det = 1 ∧
      (red r).mapMatrix M = turn) ↔
    ∃ a b : R r, M = a • (1 : Mat r) + b • model r ∧
      2*a = b-1 ∧ 3*(b-1) = 0 ∧ red r b = 1 := by
  constructor
  · rintro ⟨hc,ht,hd,hr⟩
    obtain ⟨a,b,rfl⟩ := (model_centralizer M).mp hc
    simp [central_matrix, Matrix.trace_fin_two] at ht
    simp [central_matrix, Matrix.det_fin_two] at hd
    have hr' := congrArg (fun X : Mat3 => X 0 1) hr
    simp [central_matrix, RingHom.mapMatrix_apply, turn] at hr'
    have ha : 2*a = b-1 := by linear_combination ht
    refine ⟨a,b,rfl,ha,?_,hr'⟩
    have hu : IsUnit (b+1) := central_unit (by rw [map_add,hr',map_one]; decide)
    apply hu.mul_right_cancel
    linear_combination 4*hd - (2*a-b-1)*ha
  · rintro ⟨a,b,rfl,ha,hb,hr⟩
    rw [central_digit_matrix ha hb]
    exact digit_valid _ hb (by rw [map_sub,hr,map_one,sub_self])

theorem central_digits_iff (M : Mat r) :
    (M * model r = model r * M ∧ M.trace = -1 ∧ M.det = 1 ∧
      (red r).mapMatrix M = turn) ↔
    ∃ d : R r, M = !![1,-1-d;3,-2] ∧ 3*d = 0 ∧ red r d = 0 := by
  constructor
  · intro h
    obtain ⟨a,b,rfl,ha,hb,hr⟩ := (central_iff M).mp h
    exact ⟨b-1, central_digit_matrix ha hb, hb, by rw [map_sub,hr,map_one,sub_self]⟩
  · rintro ⟨d,rfl,hk,hd⟩
    exact digit_valid d hk hd

end CompactDualSpectrum.GridComparison.P256.Hesse.Tower

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.central_matrix
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.model_centralizer
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.central_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.central_digits_iff
