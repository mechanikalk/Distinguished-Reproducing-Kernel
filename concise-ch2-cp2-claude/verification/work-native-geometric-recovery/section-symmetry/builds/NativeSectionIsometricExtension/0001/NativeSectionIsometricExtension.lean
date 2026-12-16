import NativeSectionCompletedAction
import NativeHyperbolicSectionSymmetry

/-! Energy preservation of the two concrete kernel symmetries makes their
pointwise action on Cauchy representatives independent of the representative.
The point relations also give the dihedral relation on finite sections. -/
set_option genInjectivity false
namespace Concise.NativeSectionSymmetry
open NativeSectionCauchy
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeHyperbolicSectionSymmetry (turn reflect)
open NativeHyperbolicBallSymmetry (turnInv)

/-- A reflection reverses the point companion. -/
theorem ball_reflect_turn (z : BallPoint) :
    NativeHyperbolicBallSymmetry.reflect (NativeHyperbolicBallSymmetry.turn z) =
      turnInv (NativeHyperbolicBallSymmetry.reflect z) := by
  apply Subtype.ext
  exact (NativeDatumPointGeometry.pointReflect_anti_commutes _ z.val).trans
    (NativeDatumPointGeometry.quarterTurn.square
      (NativeDatumPointGeometry.quarterTurn.act (NativeDatumPointGeometry.pointReflect z.val))).symm

/-- The same relation holds on the finite section quotient. -/
theorem finite_reflect_turn (a : Section) :
    reflect (turn a) = turn (turn (turn (reflect a))) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  let w := turnInv (NativeHyperbolicBallSymmetry.reflect z)
  have h : NativeHyperbolicBallSymmetry.reflect (NativeHyperbolicBallSymmetry.turn w) = z := by
    unfold w
    rw [NativeHyperbolicBallSymmetry.turn_turnInv,NativeHyperbolicBallSymmetry.reflect_involutive]
  calc
    _ = NativeHyperbolicSectionCarrier.evaluate (reflect (turn a))
        (NativeHyperbolicBallSymmetry.reflect (NativeHyperbolicBallSymmetry.turn w)) :=
          congrArg _ h.symm
    _ = NativeGaussianScalarAlgebra.star (NativeHyperbolicSectionCarrier.evaluate a w) := by
      rw [NativeHyperbolicSectionSymmetry.evaluate_reflect,NativeHyperbolicSectionSymmetry.evaluate_turn]
    _ = NativeHyperbolicSectionCarrier.evaluate (turn (turn (turn (reflect a))))
        (turnInv (NativeHyperbolicBallSymmetry.reflect w)) := by
      unfold turnInv
      rw [NativeHyperbolicSectionSymmetry.evaluate_turn,NativeHyperbolicSectionSymmetry.evaluate_turn,
          NativeHyperbolicSectionSymmetry.evaluate_turn,NativeHyperbolicSectionSymmetry.evaluate_reflect,
          NativeGaussianScalarAlgebra.star_involutive]
    _ = _ := congrArg _ ((ball_reflect_turn w).symm.trans h)

theorem turn_energy (a : Section) : energy (turn a) = energy a := by
  unfold energy
  rw [NativeHyperbolicSectionSymmetry.pairing_turn]
  rfl

theorem reflect_energy (a : Section) : energy (reflect a) = energy a := by
  unfold energy
  rw [NativeHyperbolicSectionSymmetry.pairing_reflect]

theorem turn_diff (a b : Section) : turn (diff a b) = diff (turn a) (turn b) := by
  unfold diff NativeHyperbolicSectionCarrier.neg
  rw [NativeHyperbolicSectionSymmetry.turn_add,NativeHyperbolicSectionSymmetry.turn_scale,
    NativeGaussianScalarAlgebra.star_neg,NativeGaussianScalarAlgebra.star_one]

theorem reflect_diff (a b : Section) : reflect (diff a b) = diff (reflect a) (reflect b) := by
  unfold diff NativeHyperbolicSectionCarrier.neg
  rw [NativeHyperbolicSectionSymmetry.reflect_add,NativeHyperbolicSectionSymmetry.reflect_scale]

def PreservesEnergyDifference (f : Section → Section) : Prop :=
  ∀ a b, energy (diff (f a) (f b)) = energy (diff a b)

theorem turn_isometry : PreservesEnergyDifference turn := by
  intro a b
  rw [← turn_diff,turn_energy]

theorem reflect_isometry : PreservesEnergyDifference reflect := by
  intro a b
  rw [← reflect_diff,reflect_energy]

def mapSequence (f : Section → Section) (hf : PreservesEnergyDifference f) (a : Sequence) :
    Sequence where
  values := fun n => f (a.values n)
  cauchy := by
    intro epsilon he
    obtain ⟨N,hN⟩ := a.cauchy epsilon he
    exact ⟨N,fun m n hm hn => by rw [hf]; exact hN m n hm hn⟩

theorem map_equivalent (f : Section → Section) (hf : PreservesEnergyDifference f)
    {a b : Sequence} (h : Equivalent a.values b.values) :
    Equivalent (mapSequence f hf a).values (mapSequence f hf b).values := by
  intro epsilon he
  obtain ⟨N,hN⟩ := h epsilon he
  refine ⟨N,fun n hn => ?_⟩
  change energy (diff (f (a.values n)) (f (b.values n))) < epsilon
  rw [hf]
  exact hN n hn

def extend (f : Section → Section) (hf : PreservesEnergyDifference f) :
    CompletedSection → CompletedSection :=
  Quotient.lift (fun a => ofSequence (mapSequence f hf a))
    (fun a b h => (ofSequence_eq_iff _ _).mpr (map_equivalent f hf (a := a) (b := b) h))

theorem extend_embed (f : Section → Section) (hf : PreservesEnergyDifference f) (a : Section) :
    extend f hf (embed a) = embed (f a) := rfl

theorem extend_ofSequence (f : Section → Section) (hf : PreservesEnergyDifference f) (a : Sequence) :
    extend f hf (ofSequence a) = ofSequence (mapSequence f hf a) := rfl

end Concise.NativeSectionSymmetry
