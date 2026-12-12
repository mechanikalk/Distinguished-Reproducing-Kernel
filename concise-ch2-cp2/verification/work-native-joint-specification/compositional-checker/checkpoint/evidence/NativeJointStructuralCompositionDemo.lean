import NativeJointStructuralComposition

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralCompositionDemo
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointExtensible (Proof RuleInference)
open NativeJointStructuralChecker (checkTyped check)

def infer : RuleInference Empty := fun _ _ code => nomatch code
def x : TypedTerm [.scalar] .scalar := .bound .zero
def equality : TypedFormula [.scalar] := .eq x x
def existentialBody : TypedFormula [.scalar, .scalar] :=
  .eq (.bound .zero) (.bound (.succ .zero))
def body : TypedFormula [.scalar] := .conj equality (.ex .scalar existentialBody)
def typedTarget : TypedFormula [] := .all .scalar body
def target : Formula := .all .scalar
  (.conj (.eq (.bound 0) (.bound 0)) (.ex .scalar (.eq (.bound 0) (.bound 1))))
def leaf : Proof Empty := .eqRefl
def chosen : Proof Empty := .exIntro (.bound 0) leaf
def joined : Proof Empty := .conjIntro leaf chosen
def certificate : Proof Empty := .allIntro joined

theorem leaf_accepted : checkTyped infer [.scalar] [] equality leaf = true := by decide +kernel

theorem chosen_accepted :
    checkTyped infer [.scalar] [] (.ex .scalar existentialBody) chosen = true := by
  apply NativeJointStructuralComposition.exIntro infer [.scalar] [] .scalar existentialBody
    (.bound 0) ⟨.scalar, x⟩ x leaf
  · decide +kernel
  · decide +kernel
  · exact leaf_accepted

theorem joined_accepted : checkTyped infer [.scalar] [] body joined = true :=
  NativeJointStructuralComposition.conjIntro infer [.scalar] [] equality
    (.ex .scalar existentialBody) leaf chosen leaf_accepted chosen_accepted

theorem typed_accepted : checkTyped infer [] [] typedTarget certificate = true :=
  NativeJointStructuralComposition.allIntro infer [] [] .scalar body joined joined_accepted

theorem accepted : check infer certificate target = true :=
  NativeJointStructuralComposition.close infer target typedTarget certificate
    (by decide +kernel) typed_accepted

theorem exact_raw_certificate :
    certificate = .allIntro (.conjIntro .eqRefl (.exIntro (.bound 0) .eqRefl)) := rfl

end Concise.NativeJointStructuralCompositionDemo

#print axioms Concise.NativeJointStructuralCompositionDemo.leaf_accepted
#print axioms Concise.NativeJointStructuralCompositionDemo.chosen_accepted
#print axioms Concise.NativeJointStructuralCompositionDemo.joined_accepted
#print axioms Concise.NativeJointStructuralCompositionDemo.typed_accepted
#print axioms Concise.NativeJointStructuralCompositionDemo.accepted
#print axioms Concise.NativeJointStructuralCompositionDemo.exact_raw_certificate
