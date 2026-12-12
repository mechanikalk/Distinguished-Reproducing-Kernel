import NativeJointCompanionCertificate

/-! Whole-certificate coefficient corruption and a properly sized, premise-free
attempt at determinant preservation are rejected by the actual checker. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointCompanionCertificateChecks
open NativeJointSyntax NativeJointExtensible NativeJointCompanionCertificate

def wrongFirst : P :=
  let a := Term.fst (.bound 2)
  let b := Term.snd (.bound 2)
  let delta := Term.bound 1
  let x := Term.fst (.bound 0)
  let y := Term.snd (.bound 0)
  let w := first b delta
  .eqTrans w
    (reflect [a,b,delta,x,y] [3,1,0] x w ax afirst [.neg ax,aa,.conj ab])
    (.eqSymm .fstPair)

def wrongUniqueness : P :=
  let a := Term.fst (.bound 2)
  let b := Term.snd (.bound 2)
  let delta := Term.bound 1
  let x := Term.fst (.bound 0)
  let y := Term.snd (.bound 0)
  let orthogonal := Formula.eq (orth a b x y) .zero
  let determinant := Formula.eq (det a b x y) delta
  .impElim orthogonal
    (.impIntro (.impElim determinant
      (.impIntro (.prodExt wrongFirst uniquenessSecond))
      (.conjRight orthogonal (.hyp 1))))
    (.conjLeft determinant (.hyp 0))

def wrongCertificate : P :=
  .allIntro (.allIntro (.impIntro
    (.exIntro (witness (.bound 1) (.bound 0))
      (.conjIntro (.conjIntro existenceOrthogonal existenceDeterminant)
        (.allIntro (.impIntro wrongUniqueness))))))

theorem wrong_coefficient_rejected :
    check NativeJointScalarReflectionCore.inferRule wrongCertificate sentence = false := by decide

def noUnitClaim : Formula :=
  let a := Term.fst (.bound 1)
  let b := Term.snd (.bound 1)
  let delta := Term.bound 0
  .all pairTy (.all .scalar
    (.eq (det a b (first b delta) (second a delta)) delta))

def noUnitAttempt : P :=
  let a := Term.fst (.bound 1)
  let b := Term.snd (.bound 1)
  let delta := Term.bound 0
  .allIntro (.allIntro
    (reflect [a,b,delta] [] (det a b (first b delta) (second a delta)) delta
      (adet afirst asecond) adelta []))

theorem missing_unit_rejected :
    check NativeJointScalarReflectionCore.inferRule noUnitAttempt noUnitClaim = false := by decide

#print axioms Concise.NativeJointCompanionCertificate.accepted
#print axioms Concise.NativeJointCompanionCertificate.sentence_well_formed
#print axioms wrong_coefficient_rejected
#print axioms missing_unit_rejected

end Concise.NativeJointCompanionCertificateChecks
