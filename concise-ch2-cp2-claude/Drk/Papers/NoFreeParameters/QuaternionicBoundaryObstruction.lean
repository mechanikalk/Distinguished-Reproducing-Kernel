import Drk.Papers.NoFreeParameters.VerticalRotationObstruction
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
The quaternionic Heisenberg boundary in its standard real coordinates.

The horizontal space is `Fin m → ℍ`, the vertical coordinate space is `Im ℍ`
represented by `Fin 3 → ℝ`, and the bracket is `Im (∑ i, star (x i) * y i)`.
Unit-quaternion right actions preserve the horizontal Gram form and transport
this bracket by quaternion conjugation. Two calculated conjugations obstruct
an invariant unoriented real line in the vertical layer.

For quaternionic hyperbolic dimension `n`, the horizontal index is `m = n-1`.
When `m = 0` the bracket vanishes: the second bracket layer is zero even though
the displayed vertical coordinate factor has dimension three. No claim here
identifies these geometric symmetries with the stabilizer of a complete DRK
input, or identifies an actual primitive response with this bracket layer.
-/

noncomputable section
namespace Drk.FPL.QuaternionicBoundaryObstruction

open Quaternion
open scoped BigOperators

local notation "ℍ" => Quaternion ℝ

/-- Coordinates on the imaginary quaternions, ordered `i,j,k`. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.Vertical
abbrev Vertical := Fin 3 → ℝ

/-- The actual quaternionic horizontal carrier. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.Horizontal
abbrev Horizontal (m : ℕ) := Fin m → ℍ

/-- Imaginary coordinates, as a real linear map. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.imaginary
def imaginary : ℍ →ₗ[ℝ] Vertical where
  toFun a := ![a.imI, a.imJ, a.imK]
  map_add' a b := by funext k; fin_cases k <;> simp
  map_smul' c a := by funext k; fin_cases k <;> simp

/-- The embedding of imaginary coordinates into genuine quaternions. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.pure
def pure : Vertical →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by apply Quaternion.ext <;> simp
  map_smul' c v := by apply Quaternion.ext <;> simp

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.imaginary_pure
@[simp] theorem imaginary_pure (v : Vertical) : imaginary (pure v) = v := by
  funext k; fin_cases k <;> rfl

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.pure_imaginary
theorem pure_imaginary (a : ℍ) : pure (imaginary a) = a.im := rfl

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.imaginary_im
@[simp] theorem imaginary_im (a : ℍ) : imaginary a.im = imaginary a := rfl

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.pure_injective
theorem pure_injective : Function.Injective pure := by
  intro v w h
  simpa using congrArg imaginary h

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.real_smul_mul
theorem real_smul_mul (c : ℝ) (a b : ℍ) : (c • a) * b = c • (a * b) := by
  apply Quaternion.ext <;> simp <;> ring

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.mul_real_smul
theorem mul_real_smul (c : ℝ) (a b : ℍ) : a * (c • b) = c • (a * b) := by
  apply Quaternion.ext <;> simp <;> ring

/-- Conjugation `a ↦ q a q*`, without a unit condition in its definition. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation
def conjugation (q : ℍ) : ℍ →ₗ[ℝ] ℍ where
  toFun a := q * a * star q
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' c a := by
    simp only [RingHom.id_apply, mul_real_smul, real_smul_mul]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_im
theorem conjugation_im (q a : ℍ) : conjugation q a.im = (conjugation q a).im := by
  apply Quaternion.ext <;> simp [conjugation] <;> ring

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_star_inverse
theorem conjugation_star_inverse (q : ℍ) (hq : normSq q = 1) (a : ℍ) :
    conjugation (star q) (conjugation q a) = a := by
  have h : star q * q = 1 := by rw [star_mul_self, hq, coe_one]
  simp only [conjugation, LinearMap.coe_mk, AddHom.coe_mk, star_star]
  calc
    star q * (q * a * star q) * q = (star q * q) * a * (star q * q) := by
      simp only [mul_assoc]
    _ = a := by rw [h, one_mul, mul_one]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_preserves_normSq
theorem conjugation_preserves_normSq (q : ℍ) (hq : normSq q = 1) (a : ℍ) :
    normSq (conjugation q a) = normSq a := by
  simp [conjugation, map_mul, hq]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_mul
theorem conjugation_mul (q : ℍ) (hq : normSq q = 1) (a b : ℍ) :
    conjugation q (a * b) = conjugation q a * conjugation q b := by
  have h : star q * q = 1 := by rw [star_mul_self, hq, coe_one]
  change q * (a * b) * star q = (q * a * star q) * (q * b * star q)
  calc
    q * (a * b) * star q = q * a * (star q * q) * b * star q := by
      rw [h]; simp only [mul_one, mul_assoc]
    _ = (q * a * star q) * (q * b * star q) := by simp only [mul_assoc]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_star
theorem conjugation_star (q a : ℍ) :
    conjugation q (star a) = star (conjugation q a) := by
  simp [conjugation, mul_assoc]

/-- Simultaneous quaternion conjugation fixes each real-axis label. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.conjugation_fixes_real
theorem conjugation_fixes_real (q : ℍ) (hq : normSq q = 1) (r : ℝ) :
    conjugation q (r : ℍ) = (r : ℍ) := by
  change q * (r : ℍ) * star q = (r : ℍ)
  rw [mul_coe_eq_smul, real_smul_mul, self_mul_star, hq, coe_one]
  apply Quaternion.ext <;> simp

/-- Vertical conjugation by a unit quaternion. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.verticalAction
def verticalAction (q : ℍ) (hq : normSq q = 1) : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := imaginary (conjugation q (pure v))
  invFun v := imaginary (conjugation (star q) (pure v))
  left_inv v := by
    change imaginary (conjugation (star q) (pure (imaginary (conjugation q (pure v))))) = v
    rw [pure_imaginary, conjugation_im, conjugation_star_inverse q hq,
      imaginary_im, imaginary_pure]
  right_inv v := by
    have hs : normSq (star q) = 1 := by simpa using hq
    simpa only [star_star] using
      (show imaginary (conjugation (star (star q))
        (pure (imaginary (conjugation (star q) (pure v))))) = v by
        rw [pure_imaginary, conjugation_im, conjugation_star_inverse (star q) hs,
          imaginary_im, imaginary_pure])
  map_add' v w := by simp
  map_smul' c v := by simp

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.verticalAction_imaginary
theorem verticalAction_imaginary (q : ℍ) (hq : normSq q = 1) (a : ℍ) :
    verticalAction q hq (imaginary a) = imaginary (conjugation q a) := by
  change imaginary (conjugation q (pure (imaginary a))) = _
  rw [pure_imaginary, conjugation_im, imaginary_im]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.pure_verticalAction
theorem pure_verticalAction (q : ℍ) (hq : normSq q = 1) (v : Vertical) :
    pure (verticalAction q hq v) = conjugation q (pure v) := by
  change pure (imaginary (conjugation q (pure v))) = _
  rw [pure_imaginary, ← conjugation_im]
  rfl

/-- The Euclidean vertical squared norm is preserved by the boundary action. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.verticalAction_preserves_normSq
theorem verticalAction_preserves_normSq (q : ℍ) (hq : normSq q = 1) (v : Vertical) :
    normSq (pure (verticalAction q hq v)) = normSq (pure v) := by
  rw [pure_verticalAction, conjugation_preserves_normSq q hq]

/-- The quaternionic Heisenberg bracket, normalized without a factor of two. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.bracket
def bracket {m : ℕ} (x y : Horizontal m) : Vertical :=
  imaginary (∑ i, star (x i) * y i)

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.bracket_add_left
theorem bracket_add_left {m : ℕ} (x y z : Horizontal m) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp [bracket, add_mul, Finset.sum_add_distrib]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.bracket_smul_left
theorem bracket_smul_left {m : ℕ} (c : ℝ) (x y : Horizontal m) :
    bracket (c • x) y = c • bracket x y := by
  simp [bracket, Finset.smul_sum, real_smul_mul]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.bracket_add_right
theorem bracket_add_right {m : ℕ} (x y z : Horizontal m) :
    bracket x (y + z) = bracket x y + bracket x z := by
  simp [bracket, mul_add, Finset.sum_add_distrib]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.bracket_smul_right
theorem bracket_smul_right {m : ℕ} (c : ℝ) (x y : Horizontal m) :
    bracket x (c • y) = c • bracket x y := by
  simp [bracket, Finset.smul_sum, mul_real_smul]

/-- The horizontal bracket is alternating, as required by the two-step model. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.bracket_self
theorem bracket_self {m : ℕ} (x : Horizontal m) : bracket x x = 0 := by
  simp only [bracket, map_sum, star_mul_self]
  have h : ∀ r : ℝ, imaginary (r : ℍ) = 0 := by
    intro r
    funext k; fin_cases k <;> simp [imaginary]
  simp [h]

/-- The underlying real horizontal Gram pairing. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.horizontalGram
def horizontalGram {m : ℕ} (x y : Horizontal m) : ℝ :=
  ∑ i, (star (x i) * y i).re

/-- Right multiplication by `q*` on every horizontal coordinate. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.horizontalAction
def horizontalAction (m : ℕ) (q : ℍ) (hq : normSq q = 1) :
    Horizontal m ≃ₗ[ℝ] Horizontal m where
  toFun x i := x i * star q
  invFun x i := x i * q
  left_inv x := by
    funext i
    change (x i * star q) * q = x i
    rw [mul_assoc, star_mul_self, hq, coe_one, mul_one]
  right_inv x := by
    funext i
    change (x i * q) * star q = x i
    rw [mul_assoc, self_mul_star, hq, coe_one, mul_one]
  map_add' x y := by funext i; simp [add_mul]
  map_smul' c x := by funext i; simp [real_smul_mul]

-- Review role: MAIN | QuaternionicBoundaryObstruction.bracket_equivariant
theorem bracket_equivariant {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (x y : Horizontal m) :
    bracket (horizontalAction m q hq x) (horizontalAction m q hq y) =
      verticalAction q hq (bracket x y) := by
  rw [bracket, bracket, verticalAction_imaginary]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [horizontalAction, conjugation, mul_assoc]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.conjugation_re
theorem conjugation_re (q a : ℍ) :
    (conjugation q a).re = normSq q * a.re := by
  simp [conjugation, normSq_def']
  ring

-- Review role: MAIN | QuaternionicBoundaryObstruction.horizontalAction_preserves_gram
theorem horizontalAction_preserves_gram {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (x y : Horizontal m) :
    horizontalGram (horizontalAction m q hq x) (horizontalAction m q hq y) =
      horizontalGram x y := by
  apply Finset.sum_congr rfl
  intro i _
  change (star (x i * star q) * (y i * star q)).re = _
  have h : star (x i * star q) * (y i * star q) =
      conjugation q (star (x i) * y i) := by
    simp [conjugation, mul_assoc]
  rw [h, conjugation_re, hq, one_mul]

/-- The complete vector space of the two-step quaternionic boundary algebra. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.Boundary
abbrev Boundary (m : ℕ) := Horizontal m × Vertical

/-- The central bracket on the full boundary algebra. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.boundaryBracket
def boundaryBracket {m : ℕ} (p r : Boundary m) : Boundary m :=
  (0, bracket p.1 r.1)

/-- The same unit quaternion acts on both horizontal and vertical components. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.boundaryAction
def boundaryAction (m : ℕ) (q : ℍ) (hq : normSq q = 1) :
    Boundary m ≃ₗ[ℝ] Boundary m :=
  (horizontalAction m q hq).prodCongr (verticalAction q hq)

/-- These are actual bracket automorphisms of the specified boundary algebra. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.boundaryAction_preserves_bracket
theorem boundaryAction_preserves_bracket {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (p r : Boundary m) :
    boundaryBracket (boundaryAction m q hq p) (boundaryAction m q hq r) =
      boundaryAction m q hq (boundaryBracket p r) := by
  apply Prod.ext
  · simp [boundaryAction, boundaryBracket]
  · exact bracket_equivariant q hq p.1 r.1

/-- An additional horizontal action, by simultaneous quaternion conjugation. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.horizontalConjugation
def horizontalConjugation (m : ℕ) (q : ℍ) (hq : normSq q = 1) :
    Horizontal m ≃ₗ[ℝ] Horizontal m where
  toFun x i := conjugation q (x i)
  invFun x i := conjugation (star q) (x i)
  left_inv x := by
    funext i
    exact conjugation_star_inverse q hq (x i)
  right_inv x := by
    funext i
    have hs : normSq (star q) = 1 := by simpa using hq
    simpa only [star_star] using conjugation_star_inverse (star q) hs (x i)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

-- Review role: MAIN | QuaternionicBoundaryObstruction.horizontalConjugation_bracket
theorem horizontalConjugation_bracket {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (x y : Horizontal m) :
    bracket (horizontalConjugation m q hq x) (horizontalConjugation m q hq y) =
      verticalAction q hq (bracket x y) := by
  rw [bracket, bracket, verticalAction_imaginary]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change imaginary (star (conjugation q (x i)) * conjugation q (y i)) = _
  rw [← conjugation_star, ← conjugation_mul q hq]

-- Review role: MAIN | QuaternionicBoundaryObstruction.horizontalConjugation_preserves_gram
theorem horizontalConjugation_preserves_gram {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (x y : Horizontal m) :
    horizontalGram (horizontalConjugation m q hq x) (horizontalConjugation m q hq y) =
      horizontalGram x y := by
  apply Finset.sum_congr rfl
  intro i _
  change (star (conjugation q (x i)) * conjugation q (y i)).re = _
  rw [← conjugation_star, ← conjugation_mul q hq, conjugation_re, hq, one_mul]

/-- Every real-coordinate horizontal vector is fixed by these symmetries. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.horizontalConjugation_fixes_real
theorem horizontalConjugation_fixes_real {m : ℕ} (q : ℍ) (hq : normSq q = 1)
    (x : Fin m → ℝ) :
    horizontalConjugation m q hq (fun i => (x i : ℍ)) = fun i => (x i : ℍ) := by
  funext i
  exact conjugation_fixes_real q hq (x i)

/-- Every imaginary quaternion is a bracket as soon as a horizontal coordinate exists. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.bracket_surjective
theorem bracket_surjective {m : ℕ} (a : Fin m) (z : Vertical) :
    ∃ x y : Horizontal m, bracket x y = z := by
  classical
  refine ⟨fun i => if i = a then 1 else 0,
    fun i => if i = a then pure z else 0, ?_⟩
  simp [bracket]

/-- The second bracket layer, rather than the whole Lie-algebra center. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.secondLayer
def secondLayer (m : ℕ) : Submodule ℝ Vertical :=
  Submodule.span ℝ (Set.range fun p : Horizontal m × Horizontal m => bracket p.1 p.2)

-- Review role: MAIN | QuaternionicBoundaryObstruction.secondLayer_eq_top
theorem secondLayer_eq_top {m : ℕ} (a : Fin m) : secondLayer m = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x, y, h⟩ := bracket_surjective a z
  exact Submodule.subset_span ⟨(x, y), h⟩

/-- The `n=1` quaternionic case has no horizontal bracket. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.bracket_zero_horizontal
theorem bracket_zero_horizontal (x y : Horizontal 0) : bracket x y = 0 := by
  simp [bracket]

-- Review role: MAIN | QuaternionicBoundaryObstruction.secondLayer_zero_horizontal
theorem secondLayer_zero_horizontal : secondLayer 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro z ⟨⟨x, y⟩, rfl⟩
  simp [bracket_zero_horizontal]

/-- The common coordinate in the two unit quaternions producing quarter-turns. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.halfSqrtTwo
def halfSqrtTwo : ℝ := Real.sqrt 2 / 2

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.halfSqrtTwo_sq
theorem halfSqrtTwo_sq : halfSqrtTwo ^ 2 = 1 / 2 := by
  dsimp [halfSqrtTwo]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The unit quaternion `(1+i)/sqrt(2)`. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.unitI
def unitI : ℍ := ⟨halfSqrtTwo, halfSqrtTwo, 0, 0⟩

/-- The unit quaternion `(1+j)/sqrt(2)`. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.unitJ
def unitJ : ℍ := ⟨halfSqrtTwo, 0, halfSqrtTwo, 0⟩

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.unitI_normSq
theorem unitI_normSq : normSq unitI = 1 := by
  simp [unitI, normSq_def']
  nlinarith [halfSqrtTwo_sq]

-- Review role: SUPPORT | QuaternionicBoundaryObstruction.unitJ_normSq
theorem unitJ_normSq : normSq unitJ = 1 := by
  simp [unitJ, normSq_def']
  nlinarith [halfSqrtTwo_sq]

/-- The first genuine quaternionic action is the `j,k` quarter-turn. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.unitI_verticalAction
theorem unitI_verticalAction : verticalAction unitI unitI_normSq =
    VerticalRotationObstruction.rotation 1 2 (by decide) := by
  ext v k
  fin_cases k <;>
    simp [verticalAction, imaginary, conjugation, pure, unitI,
      VerticalRotationObstruction.rotation_apply] <;>
    ring_nf <;> norm_num [halfSqrtTwo_sq] <;> ring

/-- The second genuine quaternionic action is the `k,i` quarter-turn. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.unitJ_verticalAction
theorem unitJ_verticalAction : verticalAction unitJ unitJ_normSq =
    VerticalRotationObstruction.rotation 2 0 (by decide) := by
  ext v k
  fin_cases k <;>
    simp [verticalAction, imaginary, conjugation, pure, unitJ,
      VerticalRotationObstruction.rotation_apply] <;>
    ring_nf <;> norm_num [halfSqrtTwo_sq] <;> ring

/-- The center representation supplied by all unit quaternion actions. -/
-- Review role: SUPPORT | QuaternionicBoundaryObstruction.unitQuaternionRotations
def unitQuaternionRotations (q : {q : ℍ // normSq q = 1}) :
    Vertical ≃ₗ[ℝ] Vertical := verticalAction q.val q.property

/-- No nonzero real line survives the actual quaternionic boundary rotations. -/
-- Review role: MAIN | QuaternionicBoundaryObstruction.no_invariant_vertical_line
theorem no_invariant_vertical_line :
    ¬ BoundaryInvariantLine.HasInvariantLine unitQuaternionRotations := by
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  rintro ⟨v, hv, hinv⟩
  have hi := hinv ⟨unitI, unitI_normSq⟩
  have hj := hinv ⟨unitJ, unitJ_normSq⟩
  change verticalAction unitI unitI_normSq v ∈ _ at hi
  change verticalAction unitJ unitJ_normSq v ∈ _ at hj
  rw [unitI_verticalAction] at hi
  rw [unitJ_verticalAction] at hj
  have h1 : v 1 = 0 := by
    by_contra h
    exact VerticalRotationObstruction.rotation_not_mem_span 1 2 (by decide) v h hi
  have h2 : v 2 = 0 := by
    by_contra h
    exact VerticalRotationObstruction.rotation_not_mem_span 2 0 (by decide) v h hj
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj
  have h0 : v 0 = 0 := by
    have hh := congrFun hc 2
    simpa [VerticalRotationObstruction.rotation_apply, h2] using hh.symm
  apply hv
  funext k
  fin_cases k <;> assumption

end Drk.FPL.QuaternionicBoundaryObstruction
