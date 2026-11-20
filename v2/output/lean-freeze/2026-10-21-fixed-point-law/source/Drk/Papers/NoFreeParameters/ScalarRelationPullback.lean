import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Pull back a finite target transport relation through an intertwining map.
Injectivity is unnecessary when only a scalar readout, factoring through that
map, must satisfy the relation. Target inversion conjugacy and two global
source multiplier laws then force the first multiplier to square to one.

This does not construct either lift or the factorization. Those hypotheses
describe the same proposed source/target identification explicitly. In
particular no source conjugacy relation or full group representation is
assumed, and equality after a noninjective map is not promoted to source
equality.
-/

namespace Drk.FPL.ScalarRelationPullback

variable {X Y Z : Type*}

/-- Intertwining invertible transports also intertwines their inverses,
without any injectivity or surjectivity requirement on the identification. -/
-- Review role: BRIDGE | ScalarRelationPullback.inverse_intertwining
theorem inverse_intertwining (U : X ≃ X) (A : Y ≃ Y) (Φ : X → Y)
    (h : ∀ x, A (Φ x) = Φ (U x)) (x : X) :
    Φ (U.symm x) = A.symm (Φ x) := by
  apply A.injective
  rw [h, U.apply_symm_apply, A.apply_symm_apply]

/-- The target's inversion relation is inherited after applying the
identification, even if source points are identified with one another. -/
-- Review role: MAIN | ScalarRelationPullback.image_inverting_relation
theorem image_inverting_relation (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y)
    (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y) (x : X) :
    Φ (Uj (Ui (Uj.symm x))) = Φ (Ui.symm x) := by
  calc
    Φ (Uj (Ui (Uj.symm x))) = Aj (Ai (Aj.symm (Φ x))) := by
      rw [← hj, ← hi, inverse_intertwining Uj Aj Φ hj]
    _ = Ai.symm (Φ x) := hflip (Φ x)
    _ = Φ (Ui.symm x) := (inverse_intertwining Ui Ai Φ hi x).symm

/-- An injective identification would give source equality; this stronger
conclusion is not used in the readout obstruction below. -/
-- Review role: BRIDGE | ScalarRelationPullback.source_inverting_relation_of_injective
theorem source_inverting_relation_of_injective
    (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hΦ : Function.Injective Φ)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y) (x : X) :
    Uj (Ui (Uj.symm x)) = Ui.symm x :=
  hΦ (image_inverting_relation Ui Uj Ai Aj Φ hi hj hflip x)

/-- A descended readout inherits the target relation, requiring only equality
of that readout and no injectivity of the state identification. -/
-- Review role: MAIN | ScalarRelationPullback.readout_inverting_relation
theorem readout_inverting_relation
    (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y)
    (D : X → Z) (d : Y → Z) (hD : ∀ x, D x = d (Φ x)) (x : X) :
    D (Uj (Ui (Uj.symm x))) = D (Ui.symm x) := by
  rw [hD, hD, image_inverting_relation Ui Uj Ai Aj Φ hi hj hflip]

/-- A nonzero readout with a global multiplier under an equivalence forces
that multiplier to be nonzero; it need not be postulated independently. -/
-- Review role: BRIDGE | ScalarRelationPullback.multiplier_nonzero
theorem multiplier_nonzero (U : X ≃ X) (D : X → ℂ) {a : ℂ}
    (hweight : ∀ x, D (U x) = a * D x) {x₀ : X} (h₀ : D x₀ ≠ 0) : a ≠ 0 := by
  intro ha
  have h := hweight (U.symm x₀)
  rw [U.apply_symm_apply, ha, zero_mul] at h
  exact h₀ h

/-- The finite target relation, descended nonzero scalar readout, and global
source multiplier laws force the first multiplier's square to be one.
Neither map injectivity nor a source inversion relation is a premise. -/
-- Review role: MAIN | ScalarRelationPullback.scalar_square_one_of_readout_factorization
theorem scalar_square_one_of_readout_factorization
    (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y)
    (D : X → ℂ) (d : Y → ℂ) (hD : ∀ x, D x = d (Φ x))
    (a b : ℂ) (hUi : ∀ x, D (Ui x) = a * D x)
    (hUj : ∀ x, D (Uj x) = b * D x) {x₀ : X} (h₀ : D x₀ ≠ 0) :
    a * a = 1 := by
  have hrel := readout_inverting_relation Ui Uj Ai Aj Φ hi hj hflip D d hD x₀
  have hcancelj : b * D (Uj.symm x₀) = D x₀ := by
    simpa using (hUj (Uj.symm x₀)).symm
  have hleft : D (Uj (Ui (Uj.symm x₀))) = a * D x₀ := by
    calc
      D (Uj (Ui (Uj.symm x₀))) = b * (a * D (Uj.symm x₀)) := by rw [hUj, hUi]
      _ = a * (b * D (Uj.symm x₀)) := by ring
      _ = a * D x₀ := by rw [hcancelj]
  have hinv : D (Ui.symm x₀) = a * D x₀ := hrel.symm.trans hleft
  have hcanceli : a * D (Ui.symm x₀) = D x₀ := by
    simpa using (hUi (Ui.symm x₀)).symm
  rw [hinv] at hcanceli
  apply mul_right_cancel₀ h₀
  simpa only [mul_assoc, one_mul] using hcanceli

/-- The actual quarter weight is incompatible with this descended finite
transport relation, even through a noninjective state identification. -/
-- Review role: MAIN | ScalarRelationPullback.no_quarter_weight
theorem no_quarter_weight
    (Ui Uj : X ≃ X) (Ai Aj : Y ≃ Y) (Φ : X → Y)
    (hi : ∀ x, Ai (Φ x) = Φ (Ui x))
    (hj : ∀ x, Aj (Φ x) = Φ (Uj x))
    (hflip : ∀ y, Aj (Ai (Aj.symm y)) = Ai.symm y)
    (D : X → ℂ) (d : Y → ℂ) (hD : ∀ x, D x = d (Φ x))
    (b : ℂ) (hUi : ∀ x, D (Ui x) = Complex.I * D x)
    (hUj : ∀ x, D (Uj x) = b * D x) {x₀ : X} (h₀ : D x₀ ≠ 0) : False := by
  have hsq := scalar_square_one_of_readout_factorization
    Ui Uj Ai Aj Φ hi hj hflip D d hD Complex.I b hUi hUj h₀
  rw [Complex.I_mul_I] at hsq
  norm_num at hsq

end Drk.FPL.ScalarRelationPullback
