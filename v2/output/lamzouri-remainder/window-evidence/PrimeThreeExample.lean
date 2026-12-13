import PrimeDirectCode
import PrimeDirectExamples
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three compact responses on the public coordinates

Two responses are even and the middle response records the ordinate sign.
All three are rational and the identity maps to the zero vector. After
extension to complex coordinates, the vectors at an opposite pair over
abscissa zero and the sample at abscissa eight form a basis of ℂ³.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The unsigned response at a finite point, extended by zero at infinity. -/
def unsigned (j : ℕ) : Input → ℚ
  | none => 0
  | some (x, _) => amplitude j x

/-- Executable on raw public input. -/
def coordinates (p : Input) : ℚ × ℚ × ℚ :=
  (unsigned 2 p, signed 3 p, unsigned 4 p)

theorem coordinates_injective :
    Function.Injective (fun P : P256.E.Point => coordinates (raw P)) := by
  intro P Q h
  exact signed_injective 3 (congrArg (fun c : ℚ × ℚ × ℚ => c.2.1) h)

noncomputable def vector (P : P256.E.Point) : Fin 3 → ℂ :=
  let c := coordinates (raw P)
  ![(c.1 : ℂ), (c.2.1 : ℂ), (c.2.2 : ℂ)]

theorem vector_injective : Function.Injective vector := by
  intro P Q h
  exact tag_injective 3 (congrFun h 1)

theorem vector_zero : vector 0 = 0 := by
  funext i
  fin_cases i <;> simp [vector, coordinates, raw, unsigned, signed]

theorem unsigned_neg (j : ℕ) (P : P256.E.Point) :
    unsigned j (raw (-P)) = unsigned j (raw P) := by
  cases P <;> rfl

/-- The diagonal linear map with entries `(1,-1,1)`. -/
noncomputable def signFlip : Module.End ℂ (Fin 3 → ℂ) where
  toFun X := ![X 0, -X 1, X 2]
  map_add' X Y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' c X := by funext i; fin_cases i <;> simp

theorem vector_neg (P : P256.E.Point) : vector (-P) = signFlip (vector P) := by
  change vector (-P) = ![vector P 0, -vector P 1, vector P 2]
  simp [vector, coordinates, unsigned_neg, signed_neg]

/-- A finite point above zero, distinct from the identity. -/
def yZero : ℕ :=
  46263761741508638697010950048709651021688891777877937875096931459006746039284

theorem on_zero : P256.E.Nonsingular 0 yZero := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  decide +kernel

def atZero : P256.E.Point := .some _ _ on_zero

theorem checked_examples :
    coordinates (raw atZero) = (1, 1, 1) ∧
    coordinates (raw (-atZero)) = (1, -1, 1) ∧
    coordinates (raw Examples.sample) = (1/389017, -1/141420761, 1/69173457625) ∧
    coordinates none = (0, 0, 0) := by
  rw [Examples.raw_pair.1, atZero, WeierstrassCurve.Affine.Point.neg_some]
  decide +kernel

#eval coordinates (some (0, yZero))
#eval coordinates (some (0, pR-yZero))
#eval coordinates (some (8, Examples.ordinate))
#eval coordinates none

def witnesses : Fin 3 → P256.E.Point := ![atZero, -atZero, Examples.sample]

private theorem lastEntry {α : Type*} (x y z : α) : ![x, y, z] 2 = z := rfl

/-- Three public points provide three linearly independent complex vectors. -/
theorem independent : LinearIndependent ℂ (vector ∘ witnesses) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (vector ∘ witnesses)
  have hM : M.det ≠ 0 := by
    obtain ⟨hp, hn, he, _⟩ := checked_examples
    rw [Matrix.det_fin_three]
    norm_num [M, witnesses, vector, lastEntry, hp, hn, he]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hM

theorem spans_three : Submodule.span ℂ (Set.range vector) = ⊤ := by
  have h := independent.span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨witnesses i, rfl⟩

#print axioms coordinates_injective
#print axioms vector_injective
#print axioms vector_neg
#print axioms checked_examples
#print axioms independent
#print axioms spans_three

end CompactDualSpectrum.Three
