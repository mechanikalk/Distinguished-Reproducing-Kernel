import NativeSectionIsometricExtension
import NativeSectionUniformity

/-! The completed section carrier has a conjugate-linear companion and a linear
reflection. These symmetries preserve each rational energy neighborhood and
satisfy the dihedral relations induced by their action on kernel centers. -/
set_option genInjectivity false
namespace Concise.NativeSectionSymmetry
open NativeSectionCauchy
open NativeSectionCompleteness (Close ClassCauchy Converges)
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeCauchyScalars (CompletedScalar star)

theorem extend_close {a b : CompletedSection} {epsilon : Rat}
    (f : Section → Section) (hf : PreservesEnergyDifference f) (h : Close a b epsilon) :
    Close (extend f hf a) (extend f hf b) epsilon := by
  obtain ⟨x,y,hx,hy,N,hN⟩ := h
  refine ⟨mapSequence f hf x,mapSequence f hf y,congrArg (extend f hf) hx,
    congrArg (extend f hf) hy,N,fun n hn => ?_⟩
  change energy (diff (f (x.values n)) (f (y.values n))) < epsilon
  rw [hf]
  exact hN n hn

theorem extend_cauchy (f : Section → Section) (hf : PreservesEnergyDifference f)
    {a : Nat → CompletedSection} (ha : ClassCauchy a) :
    ClassCauchy (fun n => extend f hf (a n)) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := ha epsilon he
  exact ⟨N,fun m n hm hn => extend_close f hf (hN m n hm hn)⟩

theorem extend_converges (f : Section → Section) (hf : PreservesEnergyDifference f)
    {a : Nat → CompletedSection} {x : CompletedSection} (ha : Converges a x) :
    Converges (fun n => extend f hf (a n)) (extend f hf x) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := ha epsilon he
  exact ⟨N,fun n hn => extend_close f hf (hN n hn)⟩

def turn := extend NativeHyperbolicSectionSymmetry.turn turn_isometry
def reflect := extend NativeHyperbolicSectionSymmetry.reflect reflect_isometry

theorem turn_embed (a : Section) : turn (embed a) = embed (NativeHyperbolicSectionSymmetry.turn a) := rfl

theorem reflect_embed (a : Section) : reflect (embed a) = embed (NativeHyperbolicSectionSymmetry.reflect a) := rfl

theorem turn_add (a b : CompletedSection) : turn (add a b) = add (turn a) (turn b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.turn_add _ _

theorem reflect_add (a b : CompletedSection) : reflect (add a b) = add (reflect a) (reflect b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.reflect_add _ _

theorem turn_scale (s : CompletedScalar) (a : CompletedSection) :
    turn (completedScale s a) = completedScale (star s) (turn a) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.turn_scale _ _

theorem reflect_scale (s : CompletedScalar) (a : CompletedSection) :
    reflect (completedScale s a) = completedScale s (reflect a) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.reflect_scale _ _

theorem pairing_turn (a b : CompletedSection) : pairing (turn a) (turn b) = star (pairing a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.pairing_turn _ _

theorem pairing_reflect (a b : CompletedSection) : pairing (reflect a) (reflect b) = pairing a b := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.pairing_reflect _ _

theorem turn_coherent (z : BallPoint) :
    turn (coherent z) = coherent (NativeHyperbolicBallSymmetry.turn z) :=
  congrArg embed (NativeHyperbolicSectionSymmetry.turn_coherent z)

theorem reflect_coherent (z : BallPoint) :
    reflect (coherent z) = coherent (NativeHyperbolicBallSymmetry.reflect z) :=
  congrArg embed (NativeHyperbolicSectionSymmetry.reflect_coherent z)

theorem evaluate_turn (a : CompletedSection) (z : BallPoint) :
    evaluate (turn a) (NativeHyperbolicBallSymmetry.turn z) = star (evaluate a z) := by
  rw [← reproducing,← turn_coherent,pairing_turn,reproducing]

theorem evaluate_reflect (a : CompletedSection) (z : BallPoint) :
    evaluate (reflect a) (NativeHyperbolicBallSymmetry.reflect z) = evaluate a z := by
  rw [← reproducing,← reflect_coherent,pairing_reflect,reproducing]

theorem turn_four_returns (a : CompletedSection) : turn (turn (turn (turn a))) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.turn_four_returns _

theorem reflect_involutive (a : CompletedSection) : reflect (reflect a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionSymmetry.reflect_involutive _

theorem reflect_turn (a : CompletedSection) :
    reflect (turn a) = turn (turn (turn (reflect a))) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact finite_reflect_turn _

theorem turn_close_iff (a b : CompletedSection) (epsilon : Rat) :
    Close (turn a) (turn b) epsilon ↔ Close a b epsilon := by
  have h : ∀ {x y : CompletedSection}, Close x y epsilon → Close (turn x) (turn y) epsilon :=
    fun h => extend_close _ turn_isometry h
  constructor
  · intro hxy
    simpa only [turn_four_returns] using h (h (h hxy))
  · exact h

theorem reflect_close_iff (a b : CompletedSection) (epsilon : Rat) :
    Close (reflect a) (reflect b) epsilon ↔ Close a b epsilon := by
  have h : ∀ {x y : CompletedSection}, Close x y epsilon → Close (reflect x) (reflect y) epsilon :=
    fun h => extend_close _ reflect_isometry h
  constructor
  · intro hxy
    simpa only [reflect_involutive] using h hxy
  · exact h

end Concise.NativeSectionSymmetry
