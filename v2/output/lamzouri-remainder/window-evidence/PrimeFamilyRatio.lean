import PrimeFamilyOrbits

/-!
# The local Frobenius ratio and the angular classes

In coordinates x + yδ the quotient by the conjugate is the square
divided by the norm. The residues of x and y fix its orientation.
The trace and norm equations identify the Frobenius polynomial.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

variable {m : ℕ}

def localRatio (x y : Layer m) : Mat (Layer m) :=
  P ((x^2 - 3*y^2) * (qNorm x y)⁻¹) (2*x*y * (qNorm x y)⁻¹)

theorem localRatio_mul (x y : Layer m) (u : IsUnit (qNorm x y)) :
    localRatio x y * P x (-y) = P x y := by
  have h := ZMod.mul_inv_of_unit _ u
  rw [localRatio, P_mul]
  unfold qNorm at *
  congr 1
  · linear_combination x*h
  · linear_combination y*h

private theorem unit_from27 {a : Layer m} (h : IsUnit (mod27 m a)) : IsUnit a := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, ZMod.isUnit_iff_coprime] at h
  exact (ZMod.isUnit_iff_coprime b _).mpr
    ((h.of_dvd_right (by decide : 3 ∣ 27)).pow_right _)

private theorem map27_P (x y : Layer m) :
    (mod27 m).mapMatrix (P x y) = P (mod27 m x) (mod27 m y) := by
  ext i j
  change mod27 m (P x y i j) = _
  fin_cases i <;> fin_cases j <;> simp [P]
  rw [map_ofNat]

private theorem frobenius_P {K : Type*} [CommRing K] (x y : K)
    (ht : 2*x = (t : K)) (hp : qNorm x y = (pR : K)) :
    (P x y)^2 - (t : Mat K)*P x y + (pR : Mat K) = 0 := by
  rw [sq, P_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.intCast_apply, Matrix.natCast_apply]
  fin_cases i <;> fin_cases j <;> simp [P] <;> rw [← ht]
  all_goals try rw [← hp, qNorm]
  all_goals ring

theorem localRatio_spec (x y : Layer m)
    (ht : 2*x = (t : Layer m)) (hp : qNorm x y = (pR : Layer m))
    (hx : mod27 m x = 26) (hy : mod27 m y = 19) :
    Phase (localRatio x y) ∧ orderOf (localRatio x y) = 3^(m+1) ∧
    (mod27 m).mapMatrix (localRatio x y) = mult27 := by
  have u : IsUnit (qNorm x y) := by
    apply unit_from27
    rw [qNorm, map_add, map_mul, map_pow, map_pow, map_ofNat, hx, hy]
    exact IsUnit.of_mul_eq_one 7 (by decide +kernel)
  have hn : qNorm x (-y) = qNorm x y := by simp [qNorm]
  have uy : IsUnit (P x (-y)) := by rwa [Matrix.isUnit_iff_isUnit_det, P_det, hn]
  have hc : Commute (localRatio x y) (P x (-y)) := by
    rw [Commute, SemiconjBy, localRatio, P_mul, P_mul]
    congr 1 <;> ring
  have he := localRatio_mul x y u
  refine ⟨⟨⟨_,_,rfl⟩,?_⟩,?_,?_⟩
  · have hd := congrArg Matrix.det he
    rw [Matrix.det_mul, P_det, P_det, hn] at hd
    apply u.mul_right_cancel
    rw [hd, one_mul]
  · apply frobenius_ratio_order m _ _ _ he hc uy (frobenius_P x y ht hp)
      (frobenius_P x (-y) ht (hn.trans hp))
    refine ⟨1,0,unit_from27 ?_⟩
    change IsUnit (mod27 m (y - -y))
    rw [map_sub, map_neg, hy]
    exact IsUnit.of_mul_eq_one 5 (by decide +kernel)
  · apply (uy.map (mod27 m).mapMatrix).mul_right_cancel
    rw [← map_mul, he, map27_P, map27_P, map_neg, hx, hy]
    decide +kernel

theorem classify_localRatio (x y : Layer m)
    (ht : 2*x = (t : Layer m)) (hp : qNorm x y = (pR : Layer m))
    (hx : mod27 m x = 26) (hy : mod27 m y = 19)
    {A B : Mat (Layer m)} (ha : Phase A) (hb : Phase B)
    (i i' : Fin 18) (j j' : Fin 3)
    (hA : (mod27 m).mapMatrix A = mark i j) (hB : (mod27 m).mapMatrix B = mark i' j') :
    (∃ n : ℕ, localRatio x y ^ n * A = B) ↔ i = i' := by
  obtain ⟨hl,ho,hr⟩ := localRatio_spec x y ht hp hx hy
  exact classify_phase hl ho hr ha hb i i' j j' hA hB

#print axioms localRatio_mul
#print axioms localRatio_spec
#print axioms classify_localRatio

end CompactDualSpectrum.GridComparison.P256.Hesse.Family
