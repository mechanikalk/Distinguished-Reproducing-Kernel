/- Historical comparison only. replay_swap.py inserts the archived support
   proofs and the primary Swap.lean before this section. -/
namespace Concise.Swap
open Concise.Front

universe u_1 u v

def unionPremise : Prop := oldType% Multiset.ndunion._proof_1
def erasePremise : Prop := oldType% Multiset.erase._proof_1
def consPremise : Prop := oldType% Multiset.cons._proof_1

/-- The empty union puts these two representatives in the result. -/
theorem unionSwap (h : unionPremise.{0}) : Swap :=
  @h Bool _ [] [false,true] [] [true,false] List.Perm.nil (List.Perm.swap true false [])

/-- The erased prefix is the inserted true bit in both lists. -/
theorem eraseSwap (h : erasePremise.{0}) : Swap :=
  @h Bool _ true [true,false,true] [true,true,false]
    (List.Perm.cons true (List.Perm.swap true false []))

theorem consSwap (h : consPremise.{0}) : Prefixed :=
  @h Bool true [false,true] [true,false] (List.Perm.swap true false [])

/-- Same lower bound for helper instances at any universe level.
    A distinct level can be chosen independently for each section sort. -/
theorem helperExt (h : unionPremise.{u_1} ∨ erasePremise.{u_1} ∨ consPremise.{u_1}) :
    Ext.{u,v} := by
  letI : DecidableEq (ULift.{u_1,0} Bool) := instDecidableEqULift
  let F := ULift.up.{u_1,0} false
  let T := ULift.up.{u_1,0} true
  let r := (List.isSetoid (ULift.{u_1,0} Bool)).r
  have p : r [F,T] [T,F] := List.Perm.swap T F []
  have lift : Quot.mk r [F,T] = Quot.mk r [T,F] → Ext.{u,v} :=
    classExt (a := [F,T]) (b := [T,F]) (fun l => (l.headD F).down) rfl rfl
  intro X Y f g
  rcases h with h|h|h
  · exact lift (h [] [F,T] [] [T,F] List.Perm.nil p) f g
  · exact lift (h T [T,F,T] [T,T,F] (List.Perm.cons T p)) f g
  · exact classExt (r := r) (a := [T,F,T]) (b := [T,T,F])
      (fun l => (l.tail.headD F).down) rfl rfl (h T _ _ p) f g

/-- The following four tails are checked against the original signatures. -/
theorem assignment (s : Swap) : oldType% Concise.NativeFiniteSumSemantics.allParameters_self :=
  parameterBoundary.mpr (assignmentConsequence (fun {_ _ f g} => swapExt s f g))

theorem frame (s : Swap) : oldType% Concise.NativeFrameKernelMeaning.allParameters_self :=
  frameBoundary.mpr (assignmentConsequence (fun {_ _ f g} => swapExt s f g))

theorem returned (s : Swap) : oldType% Concise.NativeKernelReturnProblemMeaning.allParameters_self :=
  returnBoundary.mpr (assignmentConsequence (fun {_ _ f g} => swapExt s f g))

theorem tail (s : Swap) : oldType% Concise.TrianglePhase.affineTail_lift :=
  tailConsequence (fun {_ _ f g} => swapExt s f g)

theorem inversion (s : Swap) : forgetInverse.{1,1,1} :=
  inverseBoundary.mpr (inversionConsequence (fun {_ _ f g} => swapExt s f g))

/-- A literal two-list equality suffices to isolate the remaining
    separation of the stored constant Cauchy sequences. -/
theorem eight (s : Swap) : residual ↔ directSeparation := by
  have e : typeExt := fun {_ _ f g} => swapExt s f g
  exact ⟨fun r => directComplex.mpr (residualReduction.mp r).2.1, fun h =>
    residualReduction.mpr ⟨assignmentConsequence e,directComplex.mp h,tailConsequence e⟩⟩

theorem helperEight (h : unionPremise.{u_1} ∨ erasePremise.{u_1} ∨ consPremise.{u_1}) :
    residual ↔ directSeparation := by
  have e : typeExt := fun {_ _ f g} => helperExt h f g
  exact ⟨fun r => directComplex.mpr (residualReduction.mp r).2.1, fun d =>
    residualReduction.mpr ⟨assignmentConsequence e,directComplex.mp d,tailConsequence e⟩⟩
end Concise.Swap
