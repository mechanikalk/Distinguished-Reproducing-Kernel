import NativeJointCertificateBuilders
import NativeJointSentence

/-! A closed raw logical proof that the output fields determine the whole
output once the companion is shared and every input section has a finite
presentation. No scalar law or geometric theorem is used as a proof rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointOutputUniquenessCertificate
open NativeJointSyntax NativeJointExtensible NativeJointSentence
open NativeJointCertificateBuilders
abbrev P := Proof Empty

def inferRule : RuleInference Empty := fun _ _ code => nomatch code

def sentence : Formula :=
  all 50 .boolean (all 51 stateTy (all 52 pointTy (all 53 outputTy (all 54 outputTy
    (.imp (generated (.free 50) (.free 51))
      (.imp (outputFields (.free 50) (.free 51) (.free 53) (.free 52))
        (.imp (outputFields (.free 50) (.free 51) (.free 54) (.free 52))
          (.eq (.free 53) (.free 54)))))))))

/-- A raw proof builder for a specified entry of a right-associated conjunction.
The checker still validates each conjunction projection and its exact formula. -/
def field (n : Nat) (formula : Formula) (proof : P) : Option (Formula × P) :=
  match n with
  | 0 => match formula with
    | .conj a b => some (a, .conjLeft b proof)
    | _ => some (formula, proof)
  | n + 1 => match formula with
    | .conj a b => field n b (.conjRight a proof)
    | _ => none

def commonField (n : Nat) (face s mu left right : Term) (hl hr : P) : Option P := do
  let (le, lp) ← field n (outputFields face s left mu) hl
  let (_, rp) ← field n (outputFields face s right mu) hr
  let .eq _ common := le | none
  return .eqTrans common lp (.eqSymm rp)

/-- Context [rows,index,right,left,companion,state,face]; hypotheses are
[input presentation,right fields,left fields,input generation]. -/
def contentWithRows : Option P := do
  let face := Term.bound 6
  let s := Term.bound 5
  let mu := Term.bound 4
  let left := Term.bound 3
  let right := Term.bound 2
  let i := Term.bound 1
  let rows := Term.bound 0
  let Γ := [.list rowTy,.index,outputTy,outputTy,pointTy,stateTy,.boolean]
  let (lf, lp) ← field 4 (outputFields face s left mu) (.hyp 2)
  let (rf, rp) ← field 4 (outputFields face s right mu) (.hyp 1)
  let (li, lproof) ← specialize Γ lf [i, rows] lp
  let (ri, rproof) ← specialize Γ rf [i, rows] rp
  let .imp premise (.eq _ common) := li | none
  let .imp rPremise _ := ri | none
  return .eqTrans common (.impElim premise lproof (.hyp 0))
    (.eqSymm (.impElim rPremise rproof (.hyp 0)))

/-- Context [index,right,left,companion,state,face]; the finite presentation
is eliminated locally, so no simultaneous selection or choice is used. -/
def contentAtIndex : Option P := do
  let face := Term.bound 5
  let s := Term.bound 4
  let i := Term.bound 0
  let Γ := [.index,outputTy,outputTy,pointTy,stateTy,.boolean]
  let (formula, proof) ← specialize Γ (generated face s) [i] (.hyp 2)
  let .ex a body := formula | none
  return .exElim a body proof (← contentWithRows)

/-- Context [right,left,companion,state,face], hypotheses [right fields,
left fields,input generation]. Products and the indexed content function
are compared extensionally using only the ordinary logical proof rules. -/
def body : Option P := do
  let face := Term.bound 4
  let s := Term.bound 3
  let mu := Term.bound 2
  let left := Term.bound 1
  let right := Term.bound 0
  let kernel ← commonField 0 face s mu left right (.hyp 1) (.hyp 0)
  let phaseEq ← commonField 2 face s mu left right (.hyp 1) (.hyp 0)
  let directionEq ← commonField 3 face s mu left right (.hyp 1) (.hyp 0)
  let (_, leftKernel) ← field 1 (outputFields face s left mu) (.hyp 1)
  let (_, rightKernel) ← field 1 (outputFields face s right mu) (.hyp 0)
  let kernelInEq : P := .eqTrans (.fst left) leftKernel
    (.eqTrans (.fst right) kernel (.eqSymm rightKernel))
  return .prodExt kernel (.prodExt kernelInEq
    (.prodExt phaseEq (.prodExt directionEq (.funExt (← contentAtIndex)))))

def certificate : P :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro
    (.impIntro (.impIntro (.impIntro (body.getD .truth))))))))

theorem builder_succeeded : body.isSome = true := by decide
theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem accepted : check inferRule certificate sentence = true := by decide

end Concise.NativeJointOutputUniquenessCertificate
