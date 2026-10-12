import Drk.Papers.NoFreeParameters.QuaternionicInverterSquare

/-!
A local phase-jet obstruction on the actual REAL H/O carriers. Only one
mixed readout and its negation are required, rather than identification of
an entire cubic kernel or an invariant primitive line. The genuine inverter
roots already preserve the full real metric and the multiplication/bracket.
Their squares fix the real test direction and reverse the imaginary one.

An ordinary or uniformly scalar-conjugating transport of a complex-valued
mixed jet has an ordinary square. Hence its value on this pair must vanish.
The label carrier has no complex module structure in the general lemma.
The scalar mixed readout, its transport, and its nonzero identification still
have to come from the SAME reproductive evaluations; this file does not
derive those supplier obligations from metric preservation alone.
-/

noncomputable section
namespace Drk.FPL.MixedPhaseIsotropyObstruction

/-- Squaring either scalar category removes the conjugation parity. -/
-- Review role: BRIDGE | MixedPhaseIsotropyObstruction.square_preserves
theorem square_preserves {E : Type*} (T : E → E → ℂ) (R : E → E)
    (htransport : (∀ x y, T (R x) (R y) = T x y) ∨
      (∀ x y, T (R x) (R y) = star (T x y))) (x y : E) :
    T (R (R x)) (R (R y)) = T x y := by
  rcases htransport with h | h
  · rw [h, h]
  · rw [h, h, star_star]

/-- One calculated negative-direction law suffices; no global bilinearity,
complex chart, or differentiability-through-limit premise is used. -/
-- Review role: MAIN | MixedPhaseIsotropyObstruction.value_zero_of_fixed_negated
theorem value_zero_of_fixed_negated {E : Type*} [Neg E]
    (T : E → E → ℂ) (R : E → E)
    (htransport : (∀ x y, T (R x) (R y) = T x y) ∨
      (∀ x y, T (R x) (R y) = star (T x y)))
    (x y : E) (hx : R (R x) = x) (hy : R (R y) = -y)
    (hneg : T x (-y) = -T x y) : T x y = 0 := by
  have h := square_preserves T R htransport x y
  rw [hx, hy, hneg] at h
  apply Complex.ext
  · have hr := congrArg Complex.re h
    simp only [Complex.neg_re] at hr
    change (T x y).re = 0
    linarith
  · have hi := congrArg Complex.im h
    simp only [Complex.neg_im] at hi
    change (T x y).im = 0
    linarith

/-- In particular, a real-bilinear mixed jet supplies its own negation law. -/
-- Review role: BRIDGE | MixedPhaseIsotropyObstruction.bilinear_value_zero
theorem bilinear_value_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) (R : E → E)
    (htransport : (∀ x y, T (R x) (R y) = T x y) ∨
      (∀ x y, T (R x) (R y) = star (T x y)))
    (x y : E) (hx : R (R x) = x) (hy : R (R y) = -y) : T x y = 0 :=
  value_zero_of_fixed_negated (fun x y => T x y) R htransport x y hx hy
    (map_neg (T x) y)

open QuaternionicBoundaryObstruction QuaternionicGeneratorContraction

/-- The two tested tangent directions in a single quaternionic coordinate. -/
-- Review role: SUPPORT | MixedPhaseIsotropyObstruction.quaternionicReal
def quaternionicReal {m : ℕ} (a : Fin m) : Horizontal m := Pi.single a 1

-- Review role: SUPPORT | MixedPhaseIsotropyObstruction.quaternionicImaginary
def quaternionicImaginary {m : ℕ} (a : Fin m) : Horizontal m := Pi.single a iUnit

/-- Both facts are calculated for the existing genuine H symmetry. -/
-- Review role: MAIN | MixedPhaseIsotropyObstruction.quaternionic_square_pair
theorem quaternionic_square_pair {m : ℕ} (a : Fin m) :
    QuaternionicInverterSquare.inverterRoot m
      (QuaternionicInverterSquare.inverterRoot m (quaternionicReal a)) = quaternionicReal a ∧
    QuaternionicInverterSquare.inverterRoot m
      (QuaternionicInverterSquare.inverterRoot m (quaternionicImaginary a)) =
        -quaternionicImaginary a := by
  constructor <;> rw [QuaternionicInverterSquare.root_square] <;> funext i
  all_goals
    by_cases hi : i = a
    · subst i
      apply Quaternion.ext <;>
        norm_num [QuaternionicInverterSquare.inverter, horizontalConjugation, conjugation,
          quaternionicReal, quaternionicImaginary, jUnit, iUnit] <;> rfl
    · simp [QuaternionicInverterSquare.inverter, horizontalConjugation, conjugation,
        quaternionicReal, quaternionicImaginary, hi]

/-- No whole-kernel formula is required: a nonzero scalar phase on this
single mixed pair contradicts ordinary-or-conjugating jet transport. -/
-- Review role: MAIN | MixedPhaseIsotropyObstruction.quaternionic_nonzero_phase_excluded
theorem quaternionic_nonzero_phase_excluded {m : ℕ} (a : Fin m)
    (T : Horizontal m → Horizontal m → ℂ)
    (htransport :
      (∀ x y, T (QuaternionicInverterSquare.inverterRoot m x)
        (QuaternionicInverterSquare.inverterRoot m y) = T x y) ∨
      (∀ x y, T (QuaternionicInverterSquare.inverterRoot m x)
        (QuaternionicInverterSquare.inverterRoot m y) = star (T x y)))
    (hneg : T (quaternionicReal a) (-quaternionicImaginary a) =
      -T (quaternionicReal a) (quaternionicImaginary a))
    (hnonzero : (T (quaternionicReal a) (quaternionicImaginary a)).im ≠ 0) : False := by
  have hz := value_zero_of_fixed_negated T (QuaternionicInverterSquare.inverterRoot m)
    htransport _ _ (quaternionic_square_pair a).1 (quaternionic_square_pair a).2 hneg
  exact hnonzero (by rw [hz]; rfl)

/-- The real unit and first Fano imaginary direction, on the existing O carrier. -/
-- Review role: SUPPORT | MixedPhaseIsotropyObstruction.octonionicReal
def octonionicReal : OctonionicBoundaryObstruction.Horizontal := (1, 0)

-- Review role: SUPPORT | MixedPhaseIsotropyObstruction.octonionicImaginary
def octonionicImaginary : OctonionicBoundaryObstruction.Horizontal :=
  (0, ![1, 0, 0, 0, 0, 0, 0])

/-- The SAME Fano product automorphism has the required square on the pair. -/
-- Review role: MAIN | MixedPhaseIsotropyObstruction.octonionic_square_pair
theorem octonionic_square_pair :
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot octonionicReal) = octonionicReal ∧
    OctonionicInverterSquare.inverterRoot
      (OctonionicInverterSquare.inverterRoot octonionicImaginary) = -octonionicImaginary := by
  constructor <;> rw [OctonionicInverterSquare.root_square]
  · simp [octonionicReal, OctonionicCompactPhaseAudit.inverter]
  · apply Prod.ext
    · simp [octonionicImaginary, OctonionicCompactPhaseAudit.inverter]
    · funext i
      fin_cases i <;>
        norm_num [octonionicImaginary, OctonionicCompactPhaseAudit.inverter,
          OctonionicCompactPhaseAudit.inverterVertical, Matrix.cons_val_succ] <;> rfl

/-- The O endpoint uses genuine Fano automorphisms and real tangent directions;
no associative group of unit octonions is postulated. -/
-- Review role: MAIN | MixedPhaseIsotropyObstruction.octonionic_nonzero_phase_excluded
theorem octonionic_nonzero_phase_excluded
    (T : OctonionicBoundaryObstruction.Horizontal → OctonionicBoundaryObstruction.Horizontal → ℂ)
    (htransport :
      (∀ x y, T (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) = T x y) ∨
      (∀ x y, T (OctonionicInverterSquare.inverterRoot x)
        (OctonionicInverterSquare.inverterRoot y) = star (T x y)))
    (hneg : T octonionicReal (-octonionicImaginary) = -T octonionicReal octonionicImaginary)
    (hnonzero : (T octonionicReal octonionicImaginary).im ≠ 0) : False := by
  have hz := value_zero_of_fixed_negated T OctonionicInverterSquare.inverterRoot
    htransport _ _ octonionic_square_pair.1 octonionic_square_pair.2 hneg
  exact hnonzero (by rw [hz]; rfl)

end Drk.FPL.MixedPhaseIsotropyObstruction
