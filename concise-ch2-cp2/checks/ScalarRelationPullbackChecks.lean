import Drk.Papers.NoFreeParameters.ScalarRelationPullback
import Mathlib.Logic.Equiv.Fin.Rotate

open Drk.FPL.ScalarRelationPullback

-- The relation is derived only after the possibly noninjective map.
example {X Y : Type*} (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y) (x : X) :
    Φ (Uj (Ui (Uj.symm x))) = Φ (Ui.symm x) :=
  image_inverting_relation Ui Uj Ai Aj Φ hi hj hflip x

-- Readout factorization suffices for the quarter-weight contradiction.
example {X Y : Type*} (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y)
    (D : X → ℂ) (d : Y → ℂ) (hD : ∀ x, D x = d (Φ x))
    (b : ℂ) (hUi : ∀ x, D (Ui x) = Complex.I * D x)
    (hUj : ∀ x, D (Uj x) = b * D x) {x₀ : X} (h₀ : D x₀ ≠ 0) : False :=
  no_quarter_weight Ui Uj Ai Aj Φ hi hj hflip D d hD b hUi hUj h₀

-- Nonzero multipliers follow from equivalence and nonzero readout.
example {X : Type*} (U : X ≃ X) (D : X → ℂ) (a : ℂ)
    (hweight : ∀ x, D (U x) = a * D x) {x₀ : X} (h₀ : D x₀ ≠ 0) : a ≠ 0 :=
  multiplier_nonzero U D hweight h₀

-- A concrete quotient diagnostic: the target is a point and the source has
-- a three-cycle. The target relation and descended nonzero scalar readout
-- hold, but source inversion conjugacy fails. This is not a DRK candidate.
example :
    let Ui := finRotate 3
    let Uj := Equiv.refl (Fin 3)
    let A := Equiv.refl Unit
    let Φ : Fin 3 → Unit := fun _ => ()
    let D : Fin 3 → ℂ := fun _ => 1
    let d : Unit → ℂ := fun _ => 1
    (¬ Function.Injective Φ) ∧
      (∀ y, A (A (A.symm y)) = A.symm y) ∧
      (∀ x, D x = d (Φ x)) ∧ D 0 ≠ 0 ∧
      Φ (Uj (Ui (Uj.symm 0))) = Φ (Ui.symm 0) ∧
      Uj (Ui (Uj.symm 0)) ≠ Ui.symm 0 ∧
      (1 : ℂ) * 1 = 1 := by
  intro Ui Uj A Φ D d
  refine ⟨?_, (by intro y; rfl), (by intro x; rfl), (by norm_num [D]), ?_, ?_, ?_⟩
  · intro h
    have h01 : (0 : Fin 3) = 1 := h rfl
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  · exact image_inverting_relation Ui Uj A A Φ
      (by intro x; rfl) (by intro x; rfl) (by intro y; rfl) 0
  · change finRotate 3 0 ≠ (finRotate 3).symm 0
    decide
  · exact scalar_square_one_of_readout_factorization Ui Uj A A Φ
      (by intro x; rfl) (by intro x; rfl) (by intro y; rfl)
      D d (by intro x; rfl) 1 1
      (by intro x; simp [D]) (by intro x; simp [D])
      (x₀ := 0) (by norm_num [D])

#print axioms inverse_intertwining
#print axioms image_inverting_relation
#print axioms source_inverting_relation_of_injective
#print axioms readout_inverting_relation
#print axioms multiplier_nonzero
#print axioms scalar_square_one_of_readout_factorization
#print axioms no_quarter_weight
