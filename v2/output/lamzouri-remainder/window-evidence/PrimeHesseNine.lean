import PrimeHesseCycle

/-!
# An obstruction to simultaneous lifts on a family

The two commutation hypotheses below come from geometric monodromy,
not from Frobenius at a chosen fiber. They are expressed on a basis
of 9-torsion in which reduction gives a basis of 3-torsion.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

abbrev Mat9 := Matrix (Fin 2) (Fin 2) (ZMod 9)

def upper : Mat9 := !![1,3; 0,1]
def lower : Mat9 := !![1,0; 3,1]

def down := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
def reduce (M : Mat9) : Mat3 := M.map down

private theorem same_mod_three (a b : ZMod 9) (h : 3*a = 3*b) : down a = down b :=
  (by decide +kernel : ∀ a b : ZMod 9, 3*a = 3*b → down a = down b) a b h

theorem reduction_scalar (M : Mat9) (hu : M*upper = upper*M)
    (hl : M*lower = lower*M) :
    ∃ a : ZMod 3, reduce M = !![a,0;0,a] := by
  have h₁ := congrArg (fun N : Mat9 => N 0 0) hu
  have h₂ := congrArg (fun N : Mat9 => N 0 0) hl
  have h₃ := congrArg (fun N : Mat9 => N 0 1) hu
  simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂ h₃
  have hb : down (M 0 1) = 0 := by
    rw [← map_zero down]
    apply same_mod_three
    rw [mul_zero, mul_comm]
    exact h₂
  have hc : down (M 1 0) = 0 := by
    rw [← map_zero down]
    apply same_mod_three
    rw [mul_zero]
    exact h₁
  have hd : down (M 1 1) = down (M 0 0) := by
    apply same_mod_three
    rw [mul_comm 3 (M 0 0)]
    rw [add_comm (M 0 1)] at h₃
    exact (add_right_cancel h₃).symm
  refine ⟨down (M 0 0), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduce, hb, hc, hd]

/-- A shared nonscalar cubic action cannot be the reduction of an
operator commuting with the two indicated level-nine transports. -/
theorem no_family_lift (M : Mat9) (hu : M*upper = upper*M) (hl : M*lower = lower*M) :
    reduce M ≠ turn ∧ reduce M ≠ turn^2 := by
  obtain ⟨a,ha⟩ := reduction_scalar M hu hl
  rw [ha]
  exact (by decide +kernel : ∀ a : ZMod 3, (!![a,0;0,a] : Mat3) ≠ turn ∧
    (!![a,0;0,a] : Mat3) ≠ turn^2) a

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.reduction_scalar
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.no_family_lift
