import PrimeFamilyP256

/-!
# The full family, including the six moving reductions

Use J=2M+I in the basis (1,δ). The scalar H and pair Z are polynomial
coordinates, so their transformation law needs no division by 3.
At a unit upper right entry they recover J even at finite precision.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

section
variable {R : Type*} [CommRing R]

def J (a b c : R) : Mat R := !![a,b;c,-a]
def height (V : Mat R) := 3*V 1 0 - V 0 1
def angular (V : Mat R) := P (3*V 1 0 + V 0 1) (-2*V 0 0)

theorem quadric (a b c : R) (h : a^2+b*c = -3) :
    (angular (J a b c)).det = height (J a b c)^2 - 36 := by
  simp [angular,height,J,P_det,qNorm]
  linear_combination 12*h

theorem height_law (x y a b c : R) :
    height (P x y * J a b c * (P x y).adjugate) = qNorm x y * height (J a b c) := by
  unfold height
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [P,J,qNorm,Matrix.adjugate_fin_two]
  ring

theorem angle_law (x y a b c : R) :
    angular (P x y * J a b c * (P x y).adjugate) = (P x y)^2 * angular (J a b c) := by
  rw [sq, P_mul, angular, angular, P_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  congr 1 <;> simp [P,J,Matrix.adjugate_fin_two] <;> ring

theorem height_angular_action (x y a b c : R) (Q L : Mat R)
    (hu : IsUnit (qNorm x y)) (he : P x y * J a b c = Q * P x y)
    (hl : L * (P x y).adjugate = P x y) :
    height Q = height (J a b c) ∧ angular Q = L * angular (J a b c) := by
  have hq : P x y * J a b c * (P x y).adjugate = qNorm x y • Q := by
    rw [he, mul_assoc, Matrix.mul_adjugate, P_det, Matrix.mul_smul, mul_one]
  have hx := height_law x y a b c
  have hz := angle_law x y a b c
  rw [hq] at hx hz
  have hh : (P x y)^2 = qNorm x y • L := by
    calc
      _ = (L * (P x y).adjugate) * P x y := by rw [hl,sq]
      _ = _ := by rw [mul_assoc, Matrix.adjugate_mul, P_det, Matrix.mul_smul, mul_one]
  constructor
  · apply hu.mul_left_cancel
    rw [← hx]
    simp [height,mul_sub,mul_left_comm]
  · rw [hh,Matrix.smul_mul] at hz
    have ha : angular (qNorm x y • Q) = qNorm x y • angular Q := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [angular,P] <;> ring
    rw [ha] at hz
    ext i j
    apply hu.mul_left_cancel
    exact congrArg (fun V : Mat R => V i j) hz

/-- Recovery from the quadric on the six reductions with b a unit. -/
theorem recover_unit (h2 : IsUnit (2:R)) {a b c d e f : R}
    (hu : IsUnit b) (h : a^2+b*c = -3) (g : d^2+e*f = -3)
    (hs : height (J a b c) = height (J d e f))
    (hz : angular (J a b c) = angular (J d e f)) :
    a = d ∧ b = e ∧ c = f := by
  have h₁ := congrArg (fun X : Mat R => X 0 0) hz
  have h₂ := congrArg (fun X : Mat R => X 1 0) hz
  simp [angular,height,P,J] at h₁ h₂ hs
  have ha : a = d := h2.mul_left_cancel (by linear_combination h₂)
  have hb : b = e := h2.mul_left_cancel (by linear_combination h₁ - hs)
  subst d e
  exact ⟨rfl,rfl,hu.mul_left_cancel (by linear_combination h - g)⟩

end

variable {m : ℕ}

/-- For two angular matrices of equal unit determinant, division gives
a phase, so the entire reachability test reduces to modulus 27. -/
theorem unit_cycle_iff {L : Mat (Layer m)} (hL : Phase L)
    (ho : orderOf L = 3^(m+1)) (hr : (mod27 m).mapMatrix L = mult27)
    (a b c d : Layer m) (hu : IsUnit (P a b).det)
    (he : (P a b).det = (P c d).det) :
    (∃ n : ℕ, L^n * P a b = P c d) ↔
      ∃ i : ℕ, mult27 ^ i * (mod27 m).mapMatrix (P a b) = (mod27 m).mapMatrix (P c d) := by
  let A := P a b
  let B := P c d
  let U := B * A⁻¹
  have hm : U * A = B := by
    unfold U
    rw [mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hU : Phase U := by
    have hd : U.det = 1 := by
      apply hu.mul_right_cancel
      change U.det * A.det = 1 * A.det
      rw [← Matrix.det_mul, hm, one_mul]
      exact he.symm
    refine ⟨?_,hd⟩
    have hg : A.adjugate = P a (-b) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A,P,Matrix.adjugate_fin_two]
    have hs : A.det • U = B * A.adjugate := by
      rw [← hm,mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
    rw [hg,show B = P c d from rfl,P_mul] at hs
    obtain ⟨z,hz⟩ := hu.exists_left_inv
    have hq := congrArg (fun V : Mat (Layer m) => z • V) hs
    change z • (A.det • U) = _ at hq
    rw [smul_smul,show z * A.det = 1 from hz,one_smul] at hq
    refine ⟨z*(c*a-3*d*(-b)),z*(c*(-b)+d*a),?_⟩
    rw [hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
    ring
  have hA := (Matrix.isUnit_iff_isUnit_det A).mpr hu
  have key := same_cycle_iff_mod27 hL ho (by rw [hr,mult27_cube]) phase_one hU
  simp only [mul_one, map_one, hr] at key
  change (∃ n : ℕ, L^n * A = B) ↔
    ∃ i : ℕ, mult27 ^ i * (mod27 m).mapMatrix A = (mod27 m).mapMatrix B
  rw [← hm, map_mul]
  simp only [hA.mul_left_inj, (hA.map (mod27 m).mapMatrix).mul_left_inj]
  exact key

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.quadric
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.height_law
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.angle_law
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.height_angular_action
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.recover_unit
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.unit_cycle_iff

