import NativeJointOperatorIntertwining
import NativeJointOperatorScalarsMeaning
import NativeJointOperatorFieldBoundary
import NativeJointComplexRules

/-! The integer lattice is invariant under the actual complex phase-one
companion. Consequently its generated operator ring contains nonzero 2 but
no inverse of 2, even though halving exists on the full complex point space.
This concerns the generated ring only, not the full CH²/CP² geometry or the
possibility of a larger incidence-derived scalar field. -/
noncomputable section
namespace Concise.NativeJointActualOperatorNonfield
open NativeJointOperatorScalarsCore NativeJointOperatorScalarsCounterexample
open NativeJointOperatorScalarsMeaning NativeJointOperatorIntertwining

abbrev ActualScalar := NativeJointSentenceMeaning.LiftedScalar.{0}
abbrev ActualPoint := ActualScalar × ActualScalar

def actualGroup : PointGroup ActualPoint :=
  pointGroup NativeJointSentenceMeaning.complexOps NativeJointComplexRules.interpretation

def actualTurn : QuarterTurn actualGroup :=
  canonicalQuarterTurn NativeJointSentenceMeaning.complexOps NativeJointComplexRules.interpretation

def embed (x : Int × Int) : ActualPoint := (⟨(x.1 : ℂ)⟩, ⟨(x.2 : ℂ)⟩)

theorem embed_injective {x y : Int × Int} (h : embed x = embed y) : x = y := by
  apply Prod.ext
  · exact Int.cast_inj.mp (congrArg (fun p : ActualPoint => p.1.down) h)
  · exact Int.cast_inj.mp (congrArg (fun p : ActualPoint => p.2.down) h)

def integerEmbedding : Compatible lattice actualGroup latticeQuarterTurn actualTurn where
  map := embed
  map_zero := by
    apply Prod.ext <;> apply ULift.ext <;> exact Int.cast_zero
  map_add := by
    intro x y
    apply Prod.ext <;> apply ULift.ext
    · change ((x.1 + y.1 : Int) : ℂ) = (x.1 : ℂ) + (y.1 : ℂ)
      exact Int.cast_add _ _
    · change ((x.2 + y.2 : Int) : ℂ) = (x.2 : ℂ) + (y.2 : ℂ)
      exact Int.cast_add _ _
  map_neg := by
    intro x
    apply Prod.ext <;> apply ULift.ext
    · change ((-x.1 : Int) : ℂ) = -(x.1 : ℂ)
      exact Int.cast_neg _
    · change ((-x.2 : Int) : ℂ) = -(x.2 : ℂ)
      exact Int.cast_neg _
  map_turn := by
    intro x
    apply Prod.ext <;> apply ULift.ext
    · change ((-x.2 : Int) : ℂ) = -(1 * star (x.2 : ℂ))
      simp only [Int.cast_neg, star_intCast, one_mul]
    · change (x.1 : ℂ) = 1 * star (x.1 : ℂ)
      simp only [star_intCast, one_mul]

theorem exact_actual_turn (x : ActualPoint) :
    actualTurn.act x =
      NativeJointQuarterTurnMeaning.QuarterTurn NativeJointSentenceMeaning.complexOps
        NativeJointSentenceMeaning.complexOps.one x := rfl

theorem action_on_integer_lattice (a : ScalarWord) (x : Int × Int) :
    embed (ScalarWord.act lattice latticeQuarterTurn a x) =
      ScalarWord.act actualGroup actualTurn a (embed x) :=
  action_intertwines integerEmbedding a x

def ActualOperatorScalar := NativeJointOperatorScalarsQuotient.Scalar actualGroup actualTurn

theorem every_generated_action_preserves_lattice (a : ActualOperatorScalar) (x : Int × Int) :
    ∃ y : Int × Int,
      NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a (embed x) = embed y := by
  induction a using Quotient.inductionOn with
  | h a => exact ⟨ScalarWord.act lattice latticeQuarterTurn a x, (action_on_integer_lattice a x).symm⟩

theorem no_word_inverse_of_two :
    ¬ ∃ a : ScalarWord, ScalarWord.Equivalent actualGroup actualTurn (.mul two a) .one := by
  rintro ⟨a, ha⟩
  exact two_has_no_generated_inverse ⟨a, reflects_equivalence integerEmbedding embed_injective ha⟩

def actualTwo : ActualOperatorScalar :=
  NativeJointOperatorScalarsQuotient.ofWord actualGroup actualTurn two

theorem actual_two_ne_zero :
    actualTwo ≠ NativeJointOperatorScalarsQuotient.zero actualGroup actualTurn := by
  intro h
  exact NativeJointOperatorFieldBoundary.two_ne_zero
    (reflects_equivalence integerEmbedding embed_injective (Quotient.exact h))

theorem actual_two_has_no_inverse :
    ¬ ∃ a : ActualOperatorScalar,
      NativeJointOperatorScalarsQuotient.mul actualGroup actualTurn actualTwo a =
        NativeJointOperatorScalarsQuotient.one actualGroup actualTurn := by
  rintro ⟨a, ha⟩
  induction a using Quotient.inductionOn with
  | h a => exact no_word_inverse_of_two ⟨a, Quotient.exact ha⟩

theorem actual_nonzero_nonunit_exists :
    ∃ a : ActualOperatorScalar,
      a ≠ NativeJointOperatorScalarsQuotient.zero actualGroup actualTurn ∧
      ¬ ∃ b, NativeJointOperatorScalarsQuotient.mul actualGroup actualTurn a b =
        NativeJointOperatorScalarsQuotient.one actualGroup actualTurn :=
  ⟨actualTwo, actual_two_ne_zero, actual_two_has_no_inverse⟩

/-- The obstruction is generated-ring closure, not absence of halving in the ambient points. -/
def half (x : ActualPoint) : ActualPoint := (⟨x.1.down / 2⟩, ⟨x.2.down / 2⟩)

theorem full_point_space_allows_halving (x : ActualPoint) : actualGroup.add (half x) (half x) = x := by
  apply Prod.ext <;> apply ULift.ext
  · exact add_halves x.1.down
  · exact add_halves x.2.down

theorem halving_not_generated :
    ¬ ∃ a : ActualOperatorScalar,
      ∀ x, NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a x = half x := by
  rintro ⟨a, ha⟩
  apply actual_two_has_no_inverse
  refine ⟨a, NativeJointOperatorScalarsQuotient.action_faithful actualGroup actualTurn _ _ ?_⟩
  intro x
  have hm : NativeJointOperatorScalarsQuotient.act actualGroup actualTurn
        (NativeJointOperatorScalarsQuotient.mul actualGroup actualTurn actualTwo a) x =
      actualGroup.add (NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a x)
        (NativeJointOperatorScalarsQuotient.act actualGroup actualTurn a x) :=
    Quotient.inductionOn a (fun _ => rfl)
  exact hm.trans ((congrArg (fun y => actualGroup.add y y) (ha x)).trans
    (full_point_space_allows_halving x))

end Concise.NativeJointActualOperatorNonfield
