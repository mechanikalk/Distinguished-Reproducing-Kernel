import Drk.Papers.NoFreeParameters.CubicTransitionNoExtension
import Drk.Papers.NoFreeParameters.QuaternionicCircleContraction
import Drk.Papers.NoFreeParameters.OctonionicCompactPhaseAudit

/-!
The existing unit quaternion contraction lives inside the same real Fano
octonion carrier used by the boundary audit. Its coordinates are the existing
four-dimensional slice, with quaternion i,j,k sent to Fano axes 0,1,3.

Only a continuous nonzero embedding is needed: no associative group structure
on unit octonions is asserted. Consequently a continuous nowhere-zero complex
function on the punctured octonion carrier cannot have a nonzero integer
weight on this complex circle. Identifying a candidate compact transition
with that weight remains a separate hypothesis.
-/

noncomputable section
namespace Drk.FPL.OctonionicCircleContraction

open Quaternion OctonionicBoundaryObstruction QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding


/-- The literal quaternion four-plane in the existing Fano coordinates. -/
-- Review role: SUPPORT | OctonionicCircleContraction.quaternionSlice
def quaternionSlice : Quaternion ℝ →ₗ[ℝ] Horizontal where
  toFun q := (q.re, ![q.imI, q.imJ, 0, q.imK, 0, 0, 0])
  map_add' q r := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> simp
  map_smul' c q := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> simp

/-- The embedding agrees with the previously audited complex-coordinate
slice on all four real coordinates, not just on the complex circle. -/
-- Review role: BRIDGE | OctonionicCircleContraction.quaternionSlice_eq_slice
theorem quaternionSlice_eq_slice (q : Quaternion ℝ) :
    quaternionSlice q = OctonionicCompactPhaseAudit.slice
      (![q.re + q.imI * Complex.I, q.imJ + q.imK * Complex.I] : Fin 2 → ℂ) := by
  apply Prod.ext
  · simp [quaternionSlice, OctonionicCompactPhaseAudit.slice]
  · funext i
    fin_cases i <;> simp [quaternionSlice, OctonionicCompactPhaseAudit.slice]

/-- No quaternion coordinate is lost in the Fano slice. -/
-- Review role: MAIN | OctonionicCircleContraction.quaternionSlice_injective
theorem quaternionSlice_injective : Function.Injective quaternionSlice := by
  intro q r h
  apply Quaternion.ext
  · exact congrArg Prod.fst h
  · exact congrArg (fun x : Horizontal => x.2 0) h
  · exact congrArg (fun x : Horizontal => x.2 1) h
  · exact congrArg (fun x : Horizontal => x.2 3) h

-- Review role: BRIDGE | OctonionicCircleContraction.quaternionSlice_continuous
theorem quaternionSlice_continuous : Continuous quaternionSlice :=
  quaternionSlice.continuous_of_finiteDimensional

/-- Actual unit quaternions map into nonzero octonion coordinates. -/
-- Review role: MAIN | OctonionicCircleContraction.quaternionSlice_unit_ne_zero
theorem quaternionSlice_unit_ne_zero (q : PhaseGroup) :
    quaternionSlice (q : Quaternion ℝ) ≠ 0 := by
  intro h
  have hq : (q : Quaternion ℝ) = 0 := quaternionSlice_injective (by simpa using h)
  have hh := q.property.1
  rw [hq, star_zero, zero_mul] at hh
  exact zero_ne_one hh

/-- The punctured real octonion carrier; no multiplication is installed. -/
-- Review role: SUPPORT | OctonionicCircleContraction.Punctured
abbrev Punctured := {x : Horizontal // x ≠ 0}

/-- Bundle the same coordinate map into the punctured carrier. -/
-- Review role: SUPPORT | OctonionicCircleContraction.embedding
def embedding (q : PhaseGroup) : Punctured :=
  ⟨quaternionSlice (q : Quaternion ℝ), quaternionSlice_unit_ne_zero q⟩

-- Review role: BRIDGE | OctonionicCircleContraction.embedding_continuous
theorem embedding_continuous : Continuous embedding :=
  (quaternionSlice_continuous.comp continuous_subtype_val).subtype_mk _

/-- The contracted circle is exactly the existing octonionic compact slice
with second complex coordinate zero. -/
-- Review role: MAIN | OctonionicCircleContraction.embedding_circle
theorem embedding_circle (ζ : unitary ℂ) :
    (embedding (circleEmbedding ζ) : Horizontal) =
      OctonionicCompactPhaseAudit.slice (![ (ζ : ℂ), 0] : Fin 2 → ℂ) := by
  rfl

/-- The actual quaternion formula gives a nonzero octonionic contraction,
with its endpoints calculated in the same slice. -/
-- Review role: MAIN | OctonionicCircleContraction.contraction_endpoints
theorem contraction_endpoints (ζ : unitary ℂ) :
    embedding (QuaternionicCircleContraction.contraction 0 ζ) =
      embedding (circleEmbedding ζ) ∧
    embedding (QuaternionicCircleContraction.contraction 1 ζ) = embedding jPhase := by
  rw [QuaternionicCircleContraction.contraction_zero,
    QuaternionicCircleContraction.contraction_one]
  exact ⟨rfl, rfl⟩

-- Review role: BRIDGE | OctonionicCircleContraction.contraction_continuous
theorem contraction_continuous :
    Continuous (fun p : ℝ × unitary ℂ =>
      embedding (QuaternionicCircleContraction.contraction p.1 p.2)) :=
  embedding_continuous.comp QuaternionicCircleContraction.contraction_continuous

/-- A nonzero circle weight cannot extend continuously over the punctured
octonion carrier. The proof uses the calculated quaternion slice contraction,
not a supplied topological obstruction or an octonionic group character. -/
-- Review role: MAIN | OctonionicCircleContraction.no_nonzero_circle_weight
theorem no_nonzero_circle_weight (n : ℤ) (hn : n ≠ 0)
    (g : Punctured → ℂ) (hcont : Continuous g) (hnonzero : ∀ q, g q ≠ 0)
    (hcircle : ∀ t : ℝ,
      g (embedding (circleEmbedding (ActualPhaseCharacter.realPhase t))) =
        Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I)) : False := by
  exact CubicTransitionNoExtension.no_nonzero_circle_weight n hn
    (fun q => g (embedding q)) (hcont.comp embedding_continuous)
    (fun q => hnonzero (embedding q)) hcircle

end Drk.FPL.OctonionicCircleContraction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
