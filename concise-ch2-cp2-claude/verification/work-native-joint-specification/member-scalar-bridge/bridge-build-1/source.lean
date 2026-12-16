import NativeJointMemberScalarConclusions
import NativeJointReflectionMembership
import NativeJointOperatorScalarsMeaning

/-! Existential construction of operator scalars from a checked solution
member. J and K are extracted from the member's exact five-clause truth;
neither a fixed existence theorem nor a choice operator selects them.
The point-group laws and nonzero point still come from explicit ops/I. -/
namespace Concise.NativeJointMemberScalarBridge
open NativeJointTypedMeaning NativeJointScalarReflectionSemantics
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsMeaning (pointGroup point_nonzero)
open NativeJointMemberScalarConclusions (Conclusions)
universe u
variable {Scalar : Type u}

theorem operators_of_full (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (h : NativeJointReflectionMeaning.Full ops) :
    ∃ J : QuarterTurn (pointGroup ops I), Nonempty (Reflection (pointGroup ops I) J) := by
  rcases h with ⟨j, k, hsq, hadd, hkk, hkadd, hanti⟩
  let J : QuarterTurn (pointGroup ops I) := { act := j, additive := hadd, square := hsq }
  exact ⟨J, ⟨{ act := k, additive := hkadd, involutive := hkk, anti_commute := hanti }⟩⟩

def ScalarResult (ops : ScalarOps Scalar) (I : ComplexInterpretation ops) : Prop :=
  ∃ J : QuarterTurn (pointGroup ops I), ∃ K : Reflection (pointGroup ops I) J,
    Conclusions (pointGroup ops I) J K

theorem scalars_of_full (ops : ScalarOps Scalar) (I : ComplexInterpretation ops)
    (h : NativeJointReflectionMeaning.Full ops) : ScalarResult ops I := by
  obtain ⟨J, ⟨K⟩⟩ := operators_of_full ops I h
  exact ⟨J, K, NativeJointMemberScalarConclusions.derive (pointGroup ops I) J K
    (ops.one, ops.zero) (point_nonzero ops I)⟩

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

theorem full_of_member {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    (h : NativeJointReflectionMembership.Member s ρ) :
    NativeJointReflectionMeaning.Full (NativeJointSectionInterpretation.ops compact) :=
  (NativeJointReflectionMeaning.sentence_meaning (Index := Nat)
    (NativeJointSectionInterpretation.ops compact)).mp (NativeJointMembership.member_native h)

theorem operators_of_member {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    (h : NativeJointReflectionMembership.Member s ρ) :
    ∃ J : QuarterTurn (pointGroup (NativeJointSectionInterpretation.ops compact)
        (NativeJointSectionInterpretation.interpretation compact)),
      Nonempty (Reflection (pointGroup (NativeJointSectionInterpretation.ops compact)
        (NativeJointSectionInterpretation.interpretation compact)) J) :=
  operators_of_full _ _ (full_of_member h)

theorem scalars_of_member {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    (h : NativeJointReflectionMembership.Member s ρ) :
    ScalarResult (NativeJointSectionInterpretation.ops compact)
      (NativeJointSectionInterpretation.interpretation compact) :=
  scalars_of_full _ _ (full_of_member h)

theorem solution_scalars {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ScalarResult (NativeJointSectionInterpretation.ops compact)
      (NativeJointSectionInterpretation.interpretation compact) :=
  scalars_of_member (NativeJointReflectionMembership.solution_member s hs ρ)

end Concise.NativeJointMemberScalarBridge
