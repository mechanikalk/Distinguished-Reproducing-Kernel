import NativeJointCompositionalChunk032

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData35810 : TypedTerm cData35443 cData4 :=
  (.fst cData35487)

def cData35811 : TypedTerm cData35443 cData4 :=
  (.star cData35810)

def cData35812 : TypedTerm cData35443 cData4 :=
  (.mul cData35493 cData35811)

def cData35813 : TypedTerm cData35443 cData4 :=
  (.snd cData35487)

def cData35814 : TypedTerm cData35443 cData4 :=
  (.star cData35813)

def cData35815 : TypedTerm cData35443 cData4 :=
  (.mul cData35496 cData35814)

def cData35816 : TypedTerm cData35443 cData4 :=
  (.add cData35812 cData35815)

def cData35817 : TypedTerm cData35443 cData4 :=
  (.add cData35491 cData35816)

def cData35818 : TypedTerm cData35443 cData4 :=
  (.mul cData35817 cData35817)

def cData35819 : TypedTerm cData35443 cData4 :=
  (.mul cData35818 cData35817)

def cData35820 : TypedTerm cData35443 cData4 :=
  (.neg cData35816)

def cData35821 : TypedTerm cData35443 cData4 :=
  (.add cData35491 cData35820)

def cData35822 : TypedTerm cData35443 cData4 :=
  (.mul cData35821 cData35821)

def cData35823 : TypedTerm cData35443 cData4 :=
  (.mul cData35822 cData35821)

def cData35824 : TypedTerm cData35443 cData4 :=
  (.inv cData35823)

def cData35825 : TypedTerm cData35443 cData4 :=
  (.ite cData35490 cData35819 cData35824)

def cData35826 : TypedTerm cData35443 cData4 :=
  (.mul cData35445 cData35825)

def cData35827 : TypedTerm cData35392 cData4 :=
  (.sum cData35442 cData35826)

def cData35828 : TypedTerm cData35391 cData6 :=
  (.lam cData35827)

def cData35829 : TypedFormula cData35391 :=
  (.eq cData35441 cData35828)

def cProof528 : P :=
  (.eqSubst (.arrow (.prod .scalar .scalar) .scalar) cData11025 cData10587 cData10588 cProof466 cProof527)

theorem cAccepted528 : checkTyped inferRule cData13741 cData27436 cData35760 cProof528 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData13741 cData27436 (.arrow (.prod .scalar .scalar) .scalar) cData11025 cData10587 cData10588 cData35760 cData35829 cData35513 cData35514 cData25980 cData25975 cProof466 cProof527 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted466 cAccepted527 (by rfl))

def cProof529 : P :=
  (.impElim cData11046 cProof464 cProof528)

theorem cAccepted529 : checkTyped inferRule cData13741 cData27436 cData35758 cProof529 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13741 cData27436 cData35758 cData35760 cData11046 cProof464 cProof528 (by rfl) cAccepted464 cAccepted528)

def cProof530 : P :=
  (.impElim cData11047 cProof463 cProof529)

theorem cAccepted530 : checkTyped inferRule cData13741 cData27436 cData35719 cProof530 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13741 cData27436 cData35719 cData35758 cData11047 cProof463 cProof529 (by rfl) cAccepted463 cAccepted529)

def cProof531 : P :=
  (.impIntro cProof530)

theorem cAccepted531 : checkTyped inferRule cData13741 cData35740 cData35720 cProof531 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData13741 cData35740 cData25981 cData35719 cProof530 cAccepted530)

def cProof532 : P :=
  (.allIntro cProof531)

theorem cAccepted532 : checkTyped inferRule cData13740 cData27054 cData35721 cProof532 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData13740 cData27054 (.list (.prod .scalar (.prod .scalar .scalar))) cData35720 cProof531 cAccepted531)

def cProof533 : P :=
  (.allIntro cProof532)

theorem cAccepted533 : checkTyped inferRule cData12786 cData26650 cData35722 cProof533 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData12786 cData26650 .index cData35721 cProof532 cAccepted532)

def cProof534 : P :=
  (.conjIntro cProof462 cProof533)

theorem cAccepted534 : checkTyped inferRule cData12786 cData26650 cData35723 cProof534 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData35699 cData35722 cProof462 cProof533 cAccepted462 cAccepted533)

def cProof535 : P :=
  (.conjIntro cProof457 cProof534)

theorem cAccepted535 : checkTyped inferRule cData12786 cData26650 cData35724 cProof535 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData35696 cData35723 cProof457 cProof534 cAccepted457 cAccepted534)

def cProof536 : P :=
  (.conjIntro cProof452 cProof535)

theorem cAccepted536 : checkTyped inferRule cData12786 cData26650 cData35725 cProof536 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData35693 cData35724 cProof452 cProof535 cAccepted452 cAccepted535)

def cProof537 : P :=
  (.conjIntro cProof447 cProof536)

theorem cAccepted537 : checkTyped inferRule cData12786 cData26650 cData35726 cProof537 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData35690 cData35725 cProof447 cProof536 cAccepted447 cAccepted536)

def cProof538 : P :=
  (.conjIntro cProof442 cProof537)

theorem cAccepted538 : checkTyped inferRule cData12786 cData26650 cData35727 cProof538 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData26017 cData35726 cProof442 cProof537 cAccepted442 cAccepted537)

def cData35830 : Σ a, TypedTerm cData12786 a :=
  ⟨(.prod .scalar .scalar), cData13625⟩

def cProof539 : P :=
  (.exIntro cData5533 cProof538)

theorem cAccepted539 : checkTyped inferRule cData12786 cData26650 cData26639 cProof539 = true :=
  (NativeJointStructuralComposition.exIntro inferRule cData12786 cData26650 (.prod .scalar .scalar) cData26638 cData5533 cData35830 cData13625 cProof538 (by rfl) (by rfl) cAccepted538)

def cProof540 : P :=
  (.conjIntro cProof441 cProof539)

theorem cAccepted540 : checkTyped inferRule cData12786 cData26650 cData26640 cProof540 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData26007 cData26639 cProof441 cProof539 cAccepted441 cAccepted539)

def cProof541 : P :=
  (.conjIntro cProof440 cProof540)

theorem cAccepted541 : checkTyped inferRule cData12786 cData26650 cData26641 cProof541 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData12786 cData26650 cData26178 cData26640 cProof440 cProof540 cAccepted440 cAccepted540)

def cProof542 : P :=
  (.impIntro cProof541)

theorem cAccepted542 : checkTyped inferRule cData12786 cData26649 cData26642 cProof542 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData12786 cData26649 cData26017 cData26641 cProof541 cAccepted541)

def cProof543 : P :=
  (.impIntro cProof542)

theorem cAccepted543 : checkTyped inferRule cData12786 cData26648 cData26643 cProof543 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData12786 cData26648 cData26007 cData26642 cProof542 cAccepted542)
end Concise.NativeJointCompositionalCertificate
