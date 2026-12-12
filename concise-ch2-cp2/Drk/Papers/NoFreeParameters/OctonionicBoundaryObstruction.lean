import Drk.Papers.NoFreeParameters.BoundaryInvariantLine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Concrete reference octonionic boundary geometry, not a supplier of the complete
DRK fixed-input stabilizer. The horizontal coordinates are R + R^7 and the
second layer is R^7. The product uses the Fano triples (i,i+1,i+3) modulo 7,
with coordinates 0,...,6 corresponding to e_1,...,e_7 in Alesker--Gordon,
"Octonionic Calabi--Yau Theorem", Section 2 (2024),
https://doi.org/10.1007/s12220-024-01736-0 .

We calculate genuine product automorphisms, hence symmetries of the ordered
bracket Im(conj(x) * y). No assertion that octonionic conjugation by an
arbitrary unit is an algebra automorphism is used. Two finite automorphisms
suffice to exclude invariant unoriented real lines. Applying this reference
calculation to a DRK event still requires identifying its primitive response
and calculating stabilization of its complete input packet.
-/

noncomputable section
namespace Drk.FPL.OctonionicBoundaryObstruction

abbrev Vertical := Fin 7 → ℝ
abbrev Horizontal := ℝ × Vertical
abbrev Boundary := Horizontal × Vertical

/-- Euclidean pairing on the imaginary coordinates. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.gram
def gram (u v : Vertical) : ℝ := ∑ i, u i * v i

/-- The oriented Fano multiplication table, in imaginary coordinates. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.cross
def cross (u v : Vertical) : Vertical := ![
  (u 1 * v 3 - u 3 * v 1) + (u 4 * v 5 - u 5 * v 4) + (u 2 * v 6 - u 6 * v 2),
  (u 3 * v 0 - u 0 * v 3) + (u 2 * v 4 - u 4 * v 2) + (u 5 * v 6 - u 6 * v 5),
  (u 4 * v 1 - u 1 * v 4) + (u 3 * v 5 - u 5 * v 3) + (u 6 * v 0 - u 0 * v 6),
  (u 0 * v 1 - u 1 * v 0) + (u 5 * v 2 - u 2 * v 5) + (u 4 * v 6 - u 6 * v 4),
  (u 1 * v 2 - u 2 * v 1) + (u 6 * v 3 - u 3 * v 6) + (u 5 * v 0 - u 0 * v 5),
  (u 2 * v 3 - u 3 * v 2) + (u 0 * v 4 - u 4 * v 0) + (u 6 * v 1 - u 1 * v 6),
  (u 3 * v 4 - u 4 * v 3) + (u 1 * v 5 - u 5 * v 1) + (u 0 * v 2 - u 2 * v 0)]

/-- The real octonion product, with its parenthesization explicit. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.octMul
def octMul (x y : Horizontal) : Horizontal :=
  (x.1 * y.1 - gram x.2 y.2, x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)

-- Review role: SUPPORT | OctonionicBoundaryObstruction.octConj
def octConj (x : Horizontal) : Horizontal := (x.1, -x.2)

/-- Horizontal conjugation is an involutive real coordinate change. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.octConj_involutive
theorem octConj_involutive (x : Horizontal) : octConj (octConj x) = x := by
  simp [octConj]

/-- The ordered bracket normalization beta(x,y) = Im(conj(x) * y). -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.beta
def beta (x y : Horizontal) : Vertical := (octMul (octConj x) y).2

/-- Relation to the other common boundary convention Im(x * conj(y)).
The identification conjugates BOTH horizontal inputs; it is not a sign claim. -/
-- Review role: BRIDGE | OctonionicBoundaryObstruction.beta_other_convention
theorem beta_other_convention (x y : Horizontal) :
    (octMul x (octConj y)).2 = beta (octConj x) (octConj y) := by
  rw [beta, octConj_involutive]

/-- The two-step boundary bracket ignores central inputs. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.bracket
def bracket (x y : Boundary) : Boundary := (0, beta x.1 y.1)

/-- Every imaginary octonion is an actual bracket value, without a span closure. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.beta_one_pure
theorem beta_one_pure (z : Vertical) : beta (1, 0) (0, z) = z := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail]

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_surjective
theorem beta_surjective : Function.Surjective (fun p : Horizontal × Horizontal =>
    beta p.1 p.2) := fun z => ⟨((1, 0), (0, z)), beta_one_pure z⟩

-- Review role: MAIN | OctonionicBoundaryObstruction.bracket_range
theorem bracket_range : Set.range (fun p : Boundary × Boundary => bracket p.1 p.2) =
    {p : Boundary | p.1 = 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro hp
    refine ⟨(((1, 0), 0), ((0, p.2), 0)), ?_⟩
    simpa [bracket, beta_one_pure] using (Prod.ext hp.symm rfl : (0, p.2) = p)

-- Review role: SUPPORT | OctonionicBoundaryObstruction.beta_swap
theorem beta_swap (x y : Horizontal) : beta y x = -beta x y := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_add_left
theorem beta_add_left (x y z : Horizontal) : beta (x + y) z = beta x z + beta y z := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_add_right
theorem beta_add_right (x y z : Horizontal) : beta x (y + z) = beta x y + beta x z := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_smul_left
theorem beta_smul_left (r : ℝ) (x y : Horizontal) : beta (r • x) y = r • beta x y := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_smul_right
theorem beta_smul_right (r : ℝ) (x y : Horizontal) : beta x (r • y) = r • beta x y := by
  funext i
  fin_cases i <;> simp [beta, octMul, octConj, cross, Matrix.vecHead, Matrix.vecTail] <;> ring

-- Review role: MAIN | OctonionicBoundaryObstruction.beta_self
theorem beta_self (x : Horizontal) : beta x x = 0 := by
  funext i
  have h := congrFun (beta_swap x x) i
  change beta x x i = -(beta x x i) at h
  change beta x x i = 0
  linear_combination h / 2

/-- All bracket values are central: the lower central series ends at step two. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.bracket_bracket_left
theorem bracket_bracket_left (x y z : Boundary) : bracket (bracket x y) z = 0 := by
  apply Prod.ext
  · rfl
  · change beta 0 z.1 = 0
    simpa using beta_smul_left 0 (0 : Horizontal) z.1

-- Review role: MAIN | OctonionicBoundaryObstruction.bracket_bracket_right
theorem bracket_bracket_right (x y z : Boundary) : bracket x (bracket y z) = 0 := by
  apply Prod.ext
  · rfl
  · change beta x.1 0 = 0
    simpa using beta_smul_right 0 x.1 (0 : Horizontal)

/-- Cyclic shift of all seven imaginary coordinates. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.cycle
def cycle : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![v 1, v 2, v 3, v 4, v 5, v 6, v 0]
  invFun v := ![v 6, v 0, v 1, v 2, v 3, v 4, v 5]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' c v := by funext i; fin_cases i <;> rfl

/-- A Fano-compatible sign change: +,-,+,-,-,-,+. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.signChange
def signChange : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![v 0, -v 1, v 2, -v 3, -v 4, -v 5, v 6]
  invFun v := ![v 0, -v 1, v 2, -v 3, -v 4, -v 5, v 6]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- A finite family; a group presentation is unnecessary for line obstruction. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.verticalSymmetry
def verticalSymmetry (b : Bool) : Vertical ≃ₗ[ℝ] Vertical :=
  if b then cycle else signChange

/-- Both symmetries act on the same octonionic coordinates and fix the real unit. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.horizontalSymmetry
def horizontalSymmetry (b : Bool) : Horizontal ≃ₗ[ℝ] Horizontal :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (verticalSymmetry b)

/-- These reference symmetries fix the horizontal real axis pointwise. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.horizontal_fixes_real
theorem horizontal_fixes_real (b : Bool) (r : ℝ) :
    horizontalSymmetry b (r, 0) = (r, 0) := by
  apply Prod.ext
  · rfl
  · exact map_zero (verticalSymmetry b)

-- Review role: SUPPORT | OctonionicBoundaryObstruction.vertical_preserves_gram
theorem vertical_preserves_gram (b : Bool) (u v : Vertical) :
    gram (verticalSymmetry b u) (verticalSymmetry b v) = gram u v := by
  cases b <;> simp [verticalSymmetry, cycle, signChange, gram, Fin.sum_univ_succ]
  all_goals ring

-- Review role: MAIN | OctonionicBoundaryObstruction.vertical_preserves_cross
theorem vertical_preserves_cross (b : Bool) (u v : Vertical) :
    cross (verticalSymmetry b u) (verticalSymmetry b v) =
      verticalSymmetry b (cross u v) := by
  funext i
  cases b <;> fin_cases i <;>
    simp [verticalSymmetry, cycle, signChange, cross] <;> ring

/-- A checked octonion algebra automorphism, stronger than bracket covariance. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.horizontal_preserves_product
theorem horizontal_preserves_product (b : Bool) (x y : Horizontal) :
    octMul (horizontalSymmetry b x) (horizontalSymmetry b y) =
      horizontalSymmetry b (octMul x y) := by
  apply Prod.ext
  · exact congrArg (fun t => x.1 * y.1 - t) (vertical_preserves_gram b x.2 y.2)
  · change x.1 • verticalSymmetry b y.2 + y.1 • verticalSymmetry b x.2 +
        cross (verticalSymmetry b x.2) (verticalSymmetry b y.2) =
      verticalSymmetry b (x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)
    rw [vertical_preserves_cross, map_add, map_add, map_smul, map_smul]

-- Review role: SUPPORT | OctonionicBoundaryObstruction.horizontal_preserves_conj
theorem horizontal_preserves_conj (b : Bool) (x : Horizontal) :
    octConj (horizontalSymmetry b x) = horizontalSymmetry b (octConj x) := by
  apply Prod.ext
  · rfl
  · exact (map_neg (verticalSymmetry b) x.2).symm

/-- Ordered bracket covariance, with no exchange of the generating pair. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.beta_covariant
theorem beta_covariant (b : Bool) (x y : Horizontal) :
    beta (horizontalSymmetry b x) (horizontalSymmetry b y) =
      verticalSymmetry b (beta x y) := by
  unfold beta
  rw [horizontal_preserves_conj, horizontal_preserves_product]
  rfl

/-- The same transformation on the whole two-step reference boundary. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.boundarySymmetry
def boundarySymmetry (b : Bool) : Boundary ≃ₗ[ℝ] Boundary :=
  (horizontalSymmetry b).prodCongr (verticalSymmetry b)

-- Review role: MAIN | OctonionicBoundaryObstruction.bracket_covariant
theorem bracket_covariant (b : Bool) (x y : Boundary) :
    bracket (boundarySymmetry b x) (boundarySymmetry b y) =
      boundarySymmetry b (bracket x y) := by
  apply Prod.ext
  · exact (map_zero (horizontalSymmetry b)).symm
  · exact beta_covariant b x.1 y.1

/-- Gram pairing on the full reference boundary. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.boundaryGram
def boundaryGram (x y : Boundary) : ℝ :=
  x.1.1 * y.1.1 + gram x.1.2 y.1.2 + gram x.2 y.2

-- Review role: MAIN | OctonionicBoundaryObstruction.boundary_preserves_gram
theorem boundary_preserves_gram (b : Bool) (x y : Boundary) :
    boundaryGram (boundarySymmetry b x) (boundarySymmetry b y) = boundaryGram x y := by
  change x.1.1 * y.1.1 + gram (verticalSymmetry b x.1.2) (verticalSymmetry b y.1.2) +
    gram (verticalSymmetry b x.2) (verticalSymmetry b y.2) = _
  rw [vertical_preserves_gram, vertical_preserves_gram]
  rfl

/-- A line stable under a cyclic shift cannot have one zero coordinate unless it is zero. -/
-- Review role: SUPPORT | OctonionicBoundaryObstruction.cycle_span_nonzero_head
theorem cycle_span_nonzero_head (v : Vertical) (hv : v ≠ 0)
    (hc : cycle v ∈ Submodule.span ℝ {v}) : v 0 ≠ 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4 h5
  change c * v 0 = v 1 at h0
  change c * v 1 = v 2 at h1
  change c * v 2 = v 3 at h2
  change c * v 3 = v 4 at h3
  change c * v 4 = v 5 at h4
  change c * v 5 = v 6 at h5
  intro hz0
  have hz1 : v 1 = 0 := by simpa [hz0] using h0.symm
  have hz2 : v 2 = 0 := by simpa [hz1] using h1.symm
  have hz3 : v 3 = 0 := by simpa [hz2] using h2.symm
  have hz4 : v 4 = 0 := by simpa [hz3] using h3.symm
  have hz5 : v 5 = 0 := by simpa [hz4] using h4.symm
  have hz6 : v 6 = 0 := by simpa [hz5] using h5.symm
  apply hv
  funext i
  fin_cases i <;> assumption

/-- Two calculated octonion automorphisms exclude every unoriented real centerline. -/
-- Review role: MAIN | OctonionicBoundaryObstruction.no_invariant_line
theorem no_invariant_line : ¬ BoundaryInvariantLine.HasInvariantLine verticalSymmetry := by
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  rintro ⟨v, hv, hline⟩
  have hc : cycle v ∈ Submodule.span ℝ {v} := by simpa [verticalSymmetry] using hline true
  have hs : signChange v ∈ Submodule.span ℝ {v} := by
    simpa [verticalSymmetry] using hline false
  have hv0 := cycle_span_nonzero_head v hv hc
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hs
  have hs0 := congrFun hs 0
  have hs1 := congrFun hs 1
  change s * v 0 = v 0 at hs0
  change s * v 1 = -v 1 at hs1
  have hseq : s = 1 := (mul_right_cancel₀ hv0 (hs0.trans (one_mul (v 0)).symm))
  have hz1 : v 1 = 0 := by rw [hseq, one_mul] at hs1; linear_combination hs1 / 2
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  have h6 := congrFun hc 6
  change c * v 1 = v 2 at h1
  change c * v 2 = v 3 at h2
  change c * v 3 = v 4 at h3
  change c * v 4 = v 5 at h4
  change c * v 5 = v 6 at h5
  change c * v 6 = v 0 at h6
  have hz2 : v 2 = 0 := by simpa [hz1] using h1.symm
  have hz3 : v 3 = 0 := by simpa [hz2] using h2.symm
  have hz4 : v 4 = 0 := by simpa [hz3] using h3.symm
  have hz5 : v 5 = 0 := by simpa [hz4] using h4.symm
  have hz6 : v 6 = 0 := by simpa [hz5] using h5.symm
  exact hv0 (by simpa [hz6] using h6.symm)

/-- Any larger reference isotropy family containing these actual symmetries
inherits the same centerline obstruction. The containment is explicit. -/
-- Review role: BRIDGE | OctonionicBoundaryObstruction.no_invariant_line_of_contains
theorem no_invariant_line_of_contains {G : Type*} (rho : G → Vertical ≃ₗ[ℝ] Vertical)
    (hcontains : ∀ b, ∃ g, rho g = verticalSymmetry b) :
    ¬ BoundaryInvariantLine.HasInvariantLine rho := by
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  rintro ⟨v, hv, hline⟩
  apply no_invariant_line
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  refine ⟨v, hv, fun b => ?_⟩
  obtain ⟨g, hg⟩ := hcontains b
  exact hg ▸ hline g

end Drk.FPL.OctonionicBoundaryObstruction
