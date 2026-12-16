import NativeJointOutputUniquenessCertificate

/-! A raw logical certificate lifting unique companion data to uniqueness of
the entire source relation. Each existential companion is eliminated locally;
equality substitution then gives both outputs the same companion. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointRelationUniquenessCertificate
open NativeJointSyntax NativeJointExtensible NativeJointSentence
open NativeJointCertificateBuilders
open NativeJointOutputUniquenessCertificate (P inferRule field)

def companionUnique (s mu : Term) : Formula :=
  all 63 pointTy (.imp (companionRelation s (.free 63)) (.eq (.free 63) mu))

def sentence : Formula :=
  all 50 .boolean (all 51 stateTy (all 52 pointTy (all 53 outputTy (all 54 outputTy
    (.imp (generated (.free 50) (.free 51))
      (.imp (companionUnique (.free 51) (.free 52))
        (.imp (relation (.free 50) (.free 51) (.free 53))
          (.imp (relation (.free 50) (.free 51) (.free 54))
            (.eq (.free 53) (.free 54))))))))))

def toShared (Γ : List Ty) (face s output witness shared : Term)
    (pairProof uniqueProof : P) : Option P := do
  let comp := companionRelation s witness
  let fields := outputFields face s output witness
  let (claim, specialized) ← specialize Γ (companionUnique s shared) [witness] uniqueProof
  let .imp premise _ := claim | none
  let equality : P := .impElim premise specialized (.conjLeft fields pairProof)
  let previous : P := .conjRight comp pairProof
  return .eqSubst pointTy
    (abstractFormula 999 0 (outputFields face s output (.free 999)))
    witness shared equality previous

/-- Context [right companion,left companion,right,left,shared,state,face],
hypotheses [right pair,left pair,right relation,left relation,unique,generation]. -/
def withCompanions : Option P := do
  let face := Term.bound 6
  let s := Term.bound 5
  let shared := Term.bound 4
  let left := Term.bound 3
  let right := Term.bound 2
  let muLeft := Term.bound 1
  let muRight := Term.bound 0
  let Γ := [pointTy,pointTy,outputTy,outputTy,pointTy,stateTy,.boolean]
  let leftProof ← toShared Γ face s left muLeft shared (.hyp 1) (.hyp 4)
  let rightProof ← toShared Γ face s right muRight shared (.hyp 0) (.hyp 4)
  let (_, specialized) ← specialize Γ NativeJointOutputUniquenessCertificate.sentence
    [face,s,shared,left,right] NativeJointOutputUniquenessCertificate.certificate
  return .impElim (outputFields face s right shared)
    (.impElim (outputFields face s left shared)
      (.impElim (generated face s) specialized (.hyp 5)) leftProof) rightProof

/-- Context [left companion,right,left,shared,state,face]. -/
def withLeftCompanion : Option P := do
  let face := Term.bound 5
  let s := Term.bound 4
  let right := Term.bound 1
  let (exFormula, exProof) ← field 2 (relation face s right) (.hyp 1)
  let .ex a body := exFormula | none
  return .exElim a body exProof (← withCompanions)

/-- Context [right,left,shared,state,face]. -/
def body : Option P := do
  let face := Term.bound 4
  let s := Term.bound 3
  let left := Term.bound 1
  let (exFormula, exProof) ← field 2 (relation face s left) (.hyp 1)
  let .ex a body := exFormula | none
  return .exElim a body exProof (← withLeftCompanion)

def certificate : P :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro
    (.impIntro (.impIntro (.impIntro (.impIntro (body.getD .truth)))))))))

theorem builder_succeeded : body.isSome = true := by decide +kernel
theorem sentence_well_formed : wellFormed [] sentence = true := by decide +kernel
theorem accepted : check inferRule certificate sentence = true := by decide +kernel

end Concise.NativeJointRelationUniquenessCertificate
