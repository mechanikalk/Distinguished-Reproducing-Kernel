import NativeJointCombinedCore

/-! A closed raw proof of the pointwise adjoint identity for both kernel faces,
arbitrary two by two matrices, and arbitrary two-coordinate points. The proof
uses Boolean cases, generic computational normalization, polynomial reflection,
and congruence of the total inverse. It imports no adjoint target theorem. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointAdjointCertificate
open NativeJointSyntax NativeJointExtensible
abbrev P := Proof NativeJointCombinedCore.RuleCode
abbrev A := NativeGeometryCore.Term

def pointTy : Ty := .prod .scalar .scalar
def cube (t : Term) : Term := .mul (.mul t t) t
def kernel (face h : Term) : Term :=
  .ite face (cube (.add .one h)) (.inv (cube (.add .one (.neg h))))
def overlap (z w : Term) : Term :=
  .add (.mul (.fst z) (.star (.fst w))) (.mul (.snd z) (.star (.snd w)))
def applyMatrix (a b c d w : Term) : Term :=
  .pair (.add (.mul a (.fst w)) (.mul b (.snd w)))
    (.add (.mul c (.fst w)) (.mul d (.snd w)))
def applyAdjoint (a b c d z : Term) : Term :=
  .pair (.add (.mul (.star a) (.fst z)) (.mul (.star c) (.snd z)))
    (.add (.mul (.star b) (.fst z)) (.mul (.star d) (.snd z)))
def equation (face a b c d z w : Term) : Formula :=
  .eq (kernel face (overlap z (applyMatrix a b c d w)))
    (kernel face (overlap (applyAdjoint a b c d z) w))

def matrixBody (face : Term) : Formula :=
  all 1 .scalar (all 2 .scalar (all 3 .scalar (all 4 .scalar
    (all 5 pointTy (all 6 pointTy
      (equation face (.free 1) (.free 2) (.free 3) (.free 4) (.free 5) (.free 6)))))))
def sentence : Formula := all 0 .boolean (matrixBody (.free 0))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide

def aoverlap (z0 z1 w0 w1 : A) : A :=
  .add (.mul z0 (.conj w0)) (.mul z1 (.conj w1))
def movedLabel : A := aoverlap (.var 4) (.var 5)
  (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7)))
  (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))
def movedArgument : A := aoverlap
  (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5)))
  (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5)))
  (.var 6) (.var 7)

/-- The current context is [w,z,d,c,b,a]. Literal pair projections and the
constant Boolean branch are normalized by a separately checked generic rule. -/
def scalarStep (face : Bool) : P :=
  let a := Term.bound 5
  let b := Term.bound 4
  let c := Term.bound 3
  let d := Term.bound 2
  let z := Term.bound 1
  let w := Term.bound 0
  let original := equation (.boolean face) a b c d z w
  let normalized := NativeJointNormalizationInference.normalizedFormula
    [pointTy,pointTy,.scalar,.scalar,.scalar,.scalar] 2 32 original
  match normalized with
  | some (.eq left right) =>
      .impElim (.eq left right)
        (.rule (.inr (.inl (.restoreFormula 2 32 original))))
        (.rule (.inl ⟨[a,b,c,d,.fst z,.snd z,.fst w,.snd w], [], [],
          NativeEqualityCore.kernelProof face (.ideal movedLabel movedArgument []), left, right⟩))
  | _ => .truth

def branch (face : Bool) : P :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (scalarStep face))))))

def certificate : P :=
  .impElim (matrixBody (.boolean false))
    (.impElim (matrixBody (.boolean true))
      (.rule (.inr (.inr (.booleanCases (matrixBody (.bound 0))))))
      (branch true))
    (branch false)

theorem accepted : NativeJointCombinedCore.check certificate sentence = true := by decide

end Concise.NativeJointAdjointCertificate
