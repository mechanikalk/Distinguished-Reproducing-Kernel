import PrimeTowerCentral

/-!
# Frobenius selects a unique compatible branch

At each exponent at least two, exactly three marked conjugates commute
with the chosen model. All three project onto the same matrix one level
below. An affine expression for Frobenius with unit linear coefficient
has exactly the same commutant.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Tower

variable {r : ℕ}

/-- Over a fixed fiber, the operator x I + y C selects the centralizer
of C when y is a unit. -/
theorem affine_commutes (M : Mat r) (x y : R r) (hy : IsUnit y) :
    M * (x • (1 : Mat r) + y • model r) = (x • (1 : Mat r) + y • model r) * M ↔
      M * model r = model r * M := by
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    add_right_inj]
  constructor
  · intro h
    ext i j
    apply hy.mul_left_cancel
    exact congrArg (fun X : Mat r => X i j) h
  · exact fun h => congrArg (y • ·) h

def Fixed (M : Mat r) : Prop :=
  M * model r = model r * M ∧ M.trace = -1 ∧ M.det = 1 ∧ (red r).mapMatrix M = turn

theorem fixed_iff_orbit (M : Mat r) (x y : R r) (hy : IsUnit y) :
    Fixed M ↔
      (M * (x • (1 : Mat r) + y • model r) = (x • (1 : Mat r) + y • model r) * M ∧
       ∃ G : Mat r, (red r).mapMatrix G = 1 ∧ G.det = 1 ∧ G * model r = M * G) := by
  rw [affine_commutes M x y hy, model_orbit_iff]
  unfold Fixed
  tauto

def prev (r : ℕ) : R (r+1) →+* R r :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (r+1))) (R r)

def digit (r : ℕ) (i : Fin 3) : R (r+1) :=
  ((i.val * 3^(r+1) : ℕ) : R (r+1))

private theorem digit_killed (r : ℕ) (i : Fin 3) : 3 * digit r i = 0 := by
  have h : (3:ℕ)^(r+1+1) ∣ 3 * (i.val * 3^(r+1)) :=
    ⟨i.val, by rw [pow_succ' 3 (r+1)]; ring⟩
  simpa only [digit, Nat.cast_mul, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff _ _).mpr h

private theorem digit_reduces (r : ℕ) (i : Fin 3) : red (r+1) (digit r i) = 0 := by
  rw [digit, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_of_dvd_right (by simp [pow_succ]) _

private theorem digit_prev (r : ℕ) (i : Fin 3) : prev r (digit r i) = 0 := by
  rw [digit, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_left _ _

private theorem digit_injective (r : ℕ) : Function.Injective (digit r) := by
  intro i j h
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have he : i.val * 3^(r+1) ≡ j.val * 3^(r+1) [MOD 3 * 3^(r+1)] := by
    rw [← pow_succ']
    exact hm
  exact Fin.ext ((he.mul_right_cancel' (by positivity)).eq_of_lt_of_lt i.isLt j.isLt)

private theorem killed_is_digit (d : R (r+1)) (h : 3*d = 0) : ∃ i, d = digit r i := by
  have hd : (3:ℕ)^(r+1+1) ∣ 3*d.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact h
  conv_lhs at hd => rw [pow_succ' 3 (r+1)]
  obtain ⟨i, hi⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
  have hl := d.val_lt
  rw [hi] at hl
  conv_rhs at hl => rw [pow_succ 3 (r+1)]
  refine ⟨⟨i, Nat.lt_of_mul_lt_mul_left hl⟩, ?_⟩
  change d = ((i * 3^(r+1) : ℕ) : R (r+1))
  rw [mul_comm, ← hi, ZMod.natCast_zmod_val]

def candidate (r : ℕ) (i : Fin 3) : {M : Mat (r+1) // Fixed M} :=
  ⟨!![1, -1 - digit r i; 3, -2],
    (central_digits_iff _).mpr ⟨_, rfl, digit_killed r i, digit_reduces r i⟩⟩

theorem candidate_bijective (r : ℕ) : Function.Bijective (candidate r) := by
  constructor
  · intro i j h
    have he := congrArg (fun X : {M : Mat (r+1) // Fixed M} => X.val 0 1) h
    apply digit_injective r
    exact sub_right_inj.mp (show -1 - digit r i = -1 - digit r j from he)
  · rintro ⟨M,hM⟩
    obtain ⟨d,rfl,hd,_⟩ := (central_digits_iff M).mp hM
    obtain ⟨i,rfl⟩ := killed_is_digit d hd
    exact ⟨i,Subtype.ext rfl⟩

theorem three_fixed (r : ℕ) : Nat.card {M : Mat (r+1) // Fixed M} = 3 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (candidate_bijective r)), Nat.card_fin]

theorem fixed_parent (M : Mat (r+1)) (h : Fixed M) :
    (prev r).mapMatrix M = model r := by
  obtain ⟨d,rfl,hd,_⟩ := (central_digits_iff M).mp h
  obtain ⟨i,rfl⟩ := killed_is_digit d hd
  ext i' j
  fin_cases i' <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, model, digit_prev, map_ofNat]

theorem model_fixed (r : ℕ) : Fixed (model r) := by
  exact (central_digits_iff _).mpr ⟨0,by simp [model],mul_zero _,map_zero _⟩

/-- A fixed child exists exactly for the distinguished parent. -/
theorem has_fixed_child (N : Mat r) :
    (∃ M : Mat (r+1), Fixed M ∧ (prev r).mapMatrix M = N) ↔ N = model r := by
  constructor
  · rintro ⟨M,hM,rfl⟩
    exact fixed_parent M hM
  · rintro rfl
    exact ⟨_,model_fixed _,fixed_parent _ (model_fixed _)⟩

theorem unique_branch (F : ∀ r, Mat r) (hf : ∀ r, Fixed (F r))
    (hc : ∀ r, (prev r).mapMatrix (F (r+1)) = F r) :
    F = model := by
  funext r
  exact (hc r).symm.trans (fixed_parent _ (hf (r+1)))


/-- The two independent digits of a child of the distinguished branch. -/
def tangent (a b : ZMod 3) : Mat3 := !![a,b;0,-a]

/-- In these coordinates Frobenius acts by a shear. The central sign
does not affect conjugation. -/
theorem child_shear (a b : ZMod 3) :
    (-turn) * tangent a b * (-(turn^2)) = tangent a (b + 2*a) := by
  revert a b
  decide +kernel

theorem child_fixed (a b : ZMod 3) :
    (-turn) * tangent a b * (-(turn^2)) = tangent a b ↔ a = 0 := by
  rw [child_shear]
  constructor
  · intro h
    have he := congrArg (fun X : Mat3 => X 0 1) h
    change b + 2*a = b at he
    exact (by decide +kernel : ∀ x y : ZMod 3, y + 2*x = y → x = 0) a b he
  · rintro rfl
    simp

/-- The order-three action has no scalar eigenvalue on a free rank-one
summand at level nine. Such a scalar would satisfy this polynomial. -/
theorem no_eigenvalue_nine (x : ZMod 9) : x^2 + x + 1 ≠ 0 :=
  (by decide +kernel : ∀ y : ZMod 9, y^2 + y + 1 ≠ 0) x

end CompactDualSpectrum.GridComparison.P256.Hesse.Tower

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.affine_commutes
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.fixed_iff_orbit
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.candidate_bijective
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.three_fixed
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.fixed_parent
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.model_fixed
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.has_fixed_child
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.unique_branch
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.child_shear
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.child_fixed
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.no_eigenvalue_nine

