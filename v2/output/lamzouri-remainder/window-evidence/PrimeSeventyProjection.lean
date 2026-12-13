import PrimeSeventyDirection
import PrimeSeventyGeometry

/-!
# No projectivity on the selected complex representatives realizes finite doubling

The identity [0:1:0] is fixed. Projecting from it to [X:Z] therefore
intertwines any proposed projectivity with a linear map in dimension two.
The projected finite directions are rational even though the complex
ordinates of the chosen representatives use square roots.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private def dropY : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x := ![x 0, x 2]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

private def insertZero : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun y := ![y 0, 0, y 1]
  map_add' _ _ := by funext i; fin_cases i <;> simp
  map_smul' _ _ := by funext i; fin_cases i <;> simp

private theorem split_y (x : Fin 3 → ℂ) :
    insertZero (dropY x) + x 1 • wholeRep 0 = x := by
  change ![x 0, (0 : ℂ), x 2] + x 1 • ![0,1,0] = x
  funext j
  fin_cases j <;> simp

private theorem drop_lift (P : P256.E.Point) (hp : P ≠ 0) :
    dropY (wholeRep (lift P)) = direction P := by
  rw [lift_some P hp]
  rfl

theorem no_lift_matrix (T : Module.End ℂ (Fin 3 → ℂ)) :
    ¬ ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (wholeRep (lift P)) =
        s • wholeRep (lift ((2 : ℕ) • P)) := by
  intro step
  obtain ⟨a,_,h0⟩ := step 0
  rw [nsmul_zero, lift_zero] at h0
  let S := dropY.comp (T.comp insertZero)
  have forget (x : Fin 3 → ℂ) : dropY (T x) = S (dropY x) := by
    have h := congrArg (fun y => dropY (T y)) (split_y x)
    have hz : dropY (wholeRep 0) = 0 := by funext j; fin_cases j <;> rfl
    simp only [map_add, map_smul, h0, hz, smul_zero, add_zero] at h
    exact h.symm
  apply no_direction_double S
  intro P hp
  have hd : (2 : ℕ) • P ≠ 0 := fun he => hp (Transport.no_two_torsion P he)
  obtain ⟨s,hs,h⟩ := step P
  exact ⟨s,hs,by rw [← drop_lift P hp, ← forget, h, map_smul, drop_lift _ hd]⟩

theorem no_compact_projectivity (T : Module.End ℂ (Fin 3 → ℂ)) (ht : Function.Injective T) :
    ¬ ∀ P, Projectivization.map T ht (compactPoint P) =
      compactPoint ((2 : ℕ) • P) := by
  intro step
  apply no_lift_matrix T
  intro P
  have h := step P
  rw [compact_eq_whole,compact_eq_whole,whole,whole,Projectivization.map_mk,
    Projectivization.mk_eq_mk_iff] at h
  obtain ⟨s,hs⟩ := h
  exact ⟨s,s.ne_zero,hs.symm⟩

#print axioms no_lift_matrix
#print axioms no_compact_projectivity

end CompactDualSpectrum.Seventy

