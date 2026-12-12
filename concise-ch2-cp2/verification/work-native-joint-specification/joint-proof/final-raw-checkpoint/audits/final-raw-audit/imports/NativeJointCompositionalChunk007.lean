import NativeJointCompositionalChunk006

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData10713 : Formula :=
  (.eq (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 2)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))) (.lam (.prod .scalar .scalar) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))

def cProof112 : P :=
  (.impElim cData10713 cProof49 cProof111)

theorem cAccepted112 : checkTyped inferRule cData4244 cData5691 cData5979 cProof112 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData4244 cData5691 cData5979 cData5979 cData10713 cProof49 cProof111 (by rfl) cAccepted49 cAccepted111)

def cProof113 : P :=
  (.impElim cData10713 cProof48 cProof112)

theorem cAccepted113 : checkTyped inferRule cData4244 cData5691 cData5930 cProof113 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData4244 cData5691 cData5930 cData5979 cData10713 cProof48 cProof112 (by rfl) cAccepted48 cAccepted112)

def cData10714 : Term :=
  (.map (.bound 0) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))))) (.snd (.snd (.bound 0))))))))

def cData10715 : TypedTerm cData4244 cData16 :=
  (.bound .zero)

def cData10716 : List Ty :=
  [cData15, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10717 : TypedTerm cData10716 cData15 :=
  (.bound .zero)

def cData10718 : TypedTerm cData10716 cData4 :=
  (.fst cData10717)

def cData10719 : TypedTerm cData10716 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData10720 : TypedTerm cData10716 cData11 :=
  (.snd cData10719)

def cData10721 : TypedTerm cData10716 cData10 :=
  (.snd cData10720)

def cData10722 : TypedTerm cData10716 cData5 :=
  (.fst cData10721)

def cData10723 : TypedTerm cData10716 cData4 :=
  (.fst cData10722)

def cData10724 : TypedTerm cData10716 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData10725 : TypedTerm cData10716 cData4 :=
  (.fst cData10724)

def cData10726 : TypedTerm cData10716 cData4 :=
  (.star cData10725)

def cData10727 : TypedTerm cData10716 cData4 :=
  (.mul cData10723 cData10726)

def cData10728 : TypedTerm cData10716 cData4 :=
  (.star cData10723)

def cData10729 : TypedTerm cData10716 cData4 :=
  (.mul cData10725 cData10728)

def cData10730 : TypedTerm cData10716 cData4 :=
  (.neg cData10729)

def cData10731 : TypedTerm cData10716 cData4 :=
  (.add cData10727 cData10730)

def cData10732 : TypedTerm cData10716 cData4 :=
  (.snd cData10722)

def cData10733 : TypedTerm cData10716 cData4 :=
  (.snd cData10724)

def cData10734 : TypedTerm cData10716 cData4 :=
  (.star cData10733)

def cData10735 : TypedTerm cData10716 cData4 :=
  (.mul cData10732 cData10734)

def cData10736 : TypedTerm cData10716 cData4 :=
  (.star cData10732)

def cData10737 : TypedTerm cData10716 cData4 :=
  (.mul cData10733 cData10736)

def cData10738 : TypedTerm cData10716 cData4 :=
  (.neg cData10737)

def cData10739 : TypedTerm cData10716 cData4 :=
  (.add cData10735 cData10738)

def cData10740 : TypedTerm cData10716 cData4 :=
  (.add cData10731 cData10739)

def cData10741 : TypedTerm cData10716 cData4 :=
  (.add cData10731 cData10740)

def cData10742 : TypedTerm cData10716 cData5 :=
  (.snd cData10717)

def cData10743 : TypedTerm cData10716 cData4 :=
  (.fst cData10742)

def cData10744 : TypedTerm cData10716 cData4 :=
  (.mul cData10741 cData10743)

def cData10745 : TypedTerm cData10716 cData4 :=
  (.mul cData10723 cData10734)

def cData10746 : TypedTerm cData10716 cData4 :=
  (.mul cData10725 cData10736)

def cData10747 : TypedTerm cData10716 cData4 :=
  (.neg cData10746)

def cData10748 : TypedTerm cData10716 cData4 :=
  (.add cData10745 cData10747)

def cData10749 : TypedTerm cData10716 cData4 :=
  (.snd cData10742)

def cData10750 : TypedTerm cData10716 cData4 :=
  (.mul cData10748 cData10749)

def cData10751 : TypedTerm cData10716 cData4 :=
  (.add cData10744 cData10750)

def cData10752 : TypedTerm cData10716 cData4 :=
  (.mul cData10732 cData10726)

def cData10753 : TypedTerm cData10716 cData4 :=
  (.mul cData10733 cData10728)

def cData10754 : TypedTerm cData10716 cData4 :=
  (.neg cData10753)

def cData10755 : TypedTerm cData10716 cData4 :=
  (.add cData10752 cData10754)

def cData10756 : TypedTerm cData10716 cData4 :=
  (.mul cData10755 cData10743)

def cData10757 : TypedTerm cData10716 cData4 :=
  (.add cData10739 cData10740)

def cData10758 : TypedTerm cData10716 cData4 :=
  (.mul cData10757 cData10749)

def cData10759 : TypedTerm cData10716 cData4 :=
  (.add cData10756 cData10758)

def cData10760 : TypedTerm cData10716 cData5 :=
  (.pair cData10751 cData10759)

def cData10761 : TypedTerm cData10716 cData15 :=
  (.pair cData10718 cData10760)

def cData10762 : TypedTerm cData4244 cData16 :=
  (.map cData10715 cData10761)

def cData10763 : Σ a, TypedTerm cData4244 a :=
  ⟨(.list (.prod .scalar (.prod .scalar .scalar))), cData10762⟩

def cProof114 : P :=
  (.exIntro cData10714 cProof113)

theorem cAccepted114 : checkTyped inferRule cData4244 cData5691 cData5886 cProof114 = true :=
  (NativeJointStructuralComposition.exIntro inferRule cData4244 cData5691 (.list (.prod .scalar (.prod .scalar .scalar))) cData5885 cData10714 cData10763 cData10762 cProof113 (by rfl) (by rfl) cAccepted113)

def cData10764 : Formula :=
  (.eq (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))

def cProof115 : P :=
  (.exElim (.list (.prod .scalar (.prod .scalar .scalar))) cData10764 cProof47 cProof114)

theorem cAccepted115 : checkTyped inferRule cData4243 cData5529 cData4504 cProof115 = true :=
  (NativeJointStructuralComposition.exElim inferRule cData4243 cData5529 (.list (.prod .scalar (.prod .scalar .scalar))) cData10764 cData4281 cData4504 cProof47 cProof114 (by rfl) cAccepted47 cAccepted114)

def cProof116 : P :=
  (.allIntro cProof115)

theorem cAccepted116 : checkTyped inferRule cData4242 cData5347 cData4505 cProof116 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4242 cData5347 .index cData4504 cProof115 cAccepted115)

def cProof117 : P :=
  (.hyp 1)

theorem cAccepted117 : checkTyped inferRule cData4242 cData5347 cData4330 cProof117 = true :=
  by decide +kernel

def cData10765 : TypedTerm cData4287 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData10766 : TypedTerm cData4287 cData7 :=
  (.fst cData10765)

def cData10767 : TypedTerm cData4287 cData11 :=
  (.snd cData10765)

def cData10768 : TypedTerm cData4287 cData10 :=
  (.snd cData10767)

def cData10769 : TypedTerm cData4287 cData5 :=
  (.fst cData10768)

def cData10770 : TypedTerm cData4287 cData4 :=
  (.fst cData10769)

def cData10771 : TypedTerm cData4287 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData10772 : TypedTerm cData4287 cData4 :=
  (.fst cData10771)

def cData10773 : TypedTerm cData4287 cData4 :=
  (.star cData10772)

def cData10774 : TypedTerm cData4287 cData4 :=
  (.mul cData10770 cData10773)

def cData10775 : TypedTerm cData4287 cData4 :=
  (.star cData10770)

def cData10776 : TypedTerm cData4287 cData4 :=
  (.mul cData10772 cData10775)

def cData10777 : TypedTerm cData4287 cData4 :=
  (.neg cData10776)

def cData10778 : TypedTerm cData4287 cData4 :=
  (.add cData10774 cData10777)

def cData10779 : TypedTerm cData4287 cData4 :=
  (.snd cData10769)

def cData10780 : TypedTerm cData4287 cData4 :=
  (.snd cData10771)

def cData10781 : TypedTerm cData4287 cData4 :=
  (.star cData10780)

def cData10782 : TypedTerm cData4287 cData4 :=
  (.mul cData10779 cData10781)

def cData10783 : TypedTerm cData4287 cData4 :=
  (.star cData10779)

def cData10784 : TypedTerm cData4287 cData4 :=
  (.mul cData10780 cData10783)

def cData10785 : TypedTerm cData4287 cData4 :=
  (.neg cData10784)

def cData10786 : TypedTerm cData4287 cData4 :=
  (.add cData10782 cData10785)

def cData10787 : TypedTerm cData4287 cData4 :=
  (.add cData10778 cData10786)

def cData10788 : TypedTerm cData4287 cData4 :=
  (.add cData10778 cData10787)

def cData10789 : TypedTerm cData4287 cData4 :=
  (.mul cData10788 cData4291)

def cData10790 : TypedTerm cData4287 cData4 :=
  (.mul cData10770 cData10781)

def cData10791 : TypedTerm cData4287 cData4 :=
  (.mul cData10772 cData10783)

def cData10792 : TypedTerm cData4287 cData4 :=
  (.neg cData10791)

def cData10793 : TypedTerm cData4287 cData4 :=
  (.add cData10790 cData10792)

def cData10794 : TypedTerm cData4287 cData4 :=
  (.mul cData10793 cData4296)

def cData10795 : TypedTerm cData4287 cData4 :=
  (.add cData10789 cData10794)

def cData10796 : TypedTerm cData4287 cData4 :=
  (.mul cData10779 cData10773)

def cData10797 : TypedTerm cData4287 cData4 :=
  (.mul cData10780 cData10775)

def cData10798 : TypedTerm cData4287 cData4 :=
  (.neg cData10797)

def cData10799 : TypedTerm cData4287 cData4 :=
  (.add cData10796 cData10798)

def cData10800 : TypedTerm cData4287 cData4 :=
  (.mul cData10799 cData4291)

def cData10801 : TypedTerm cData4287 cData4 :=
  (.add cData10786 cData10787)

def cData10802 : TypedTerm cData4287 cData4 :=
  (.mul cData10801 cData4296)

def cData10803 : TypedTerm cData4287 cData4 :=
  (.add cData10800 cData10802)

def cData10804 : TypedTerm cData4287 cData5 :=
  (.pair cData10795 cData10803)

def cData10805 : TypedTerm cData4287 cData6 :=
  (.app cData10766 cData10804)

def cData10806 : TypedTerm cData4287 cData4 :=
  (.mul cData10788 cData4293)

def cData10807 : TypedTerm cData4287 cData4 :=
  (.mul cData10793 cData4297)

def cData10808 : TypedTerm cData4287 cData4 :=
  (.add cData10806 cData10807)

def cData10809 : TypedTerm cData4287 cData4 :=
  (.mul cData10799 cData4293)

def cData10810 : TypedTerm cData4287 cData4 :=
  (.mul cData10801 cData4297)

def cData10811 : TypedTerm cData4287 cData4 :=
  (.add cData10809 cData10810)

def cData10812 : TypedTerm cData4287 cData5 :=
  (.pair cData10808 cData10811)

def cData10813 : TypedTerm cData4287 cData4 :=
  (.app cData10805 cData10812)

def cData10814 : TypedTerm cData4286 cData6 :=
  (.lam cData10813)

def cData10815 : TypedTerm cData4242 cData7 :=
  (.lam cData10814)

def cData10816 : TypedTerm cData4242 cData4 :=
  (.star cData4332)

def cData10817 : TypedTerm cData4242 cData4 :=
  (.mul cData4321 cData10816)

def cData10818 : TypedTerm cData4242 cData4 :=
  (.mul cData4332 cData4322)

def cData10819 : TypedTerm cData4242 cData4 :=
  (.neg cData10818)

def cData10820 : TypedTerm cData4242 cData4 :=
  (.add cData10817 cData10819)

def cData10821 : TypedTerm cData4242 cData4 :=
  (.star cData4334)

def cData10822 : TypedTerm cData4242 cData4 :=
  (.mul cData4324 cData10821)

def cData10823 : TypedTerm cData4242 cData4 :=
  (.mul cData4334 cData4325)

def cData10824 : TypedTerm cData4242 cData4 :=
  (.neg cData10823)

def cData10825 : TypedTerm cData4242 cData4 :=
  (.add cData10822 cData10824)

def cData10826 : TypedTerm cData4242 cData4 :=
  (.add cData10820 cData10825)

def cData10827 : TypedTerm cData4242 cData4 :=
  (.add cData10820 cData10826)

def cData10828 : TypedTerm cData4242 cData4 :=
  (.mul cData10827 cData4321)

def cData10829 : TypedTerm cData4242 cData4 :=
  (.mul cData4321 cData10821)

def cData10830 : TypedTerm cData4242 cData4 :=
  (.mul cData4332 cData4325)

def cData10831 : TypedTerm cData4242 cData4 :=
  (.neg cData10830)

def cData10832 : TypedTerm cData4242 cData4 :=
  (.add cData10829 cData10831)

def cData10833 : TypedTerm cData4242 cData4 :=
  (.mul cData10832 cData4324)

def cData10834 : TypedTerm cData4242 cData4 :=
  (.add cData10828 cData10833)

def cData10835 : TypedTerm cData4242 cData4 :=
  (.mul cData4324 cData10816)

def cData10836 : TypedTerm cData4242 cData4 :=
  (.mul cData4334 cData4322)

def cData10837 : TypedTerm cData4242 cData4 :=
  (.neg cData10836)

def cData10838 : TypedTerm cData4242 cData4 :=
  (.add cData10835 cData10837)

def cData10839 : TypedTerm cData4242 cData4 :=
  (.mul cData10838 cData4321)

def cData10840 : TypedTerm cData4242 cData4 :=
  (.add cData10825 cData10826)

def cData10841 : TypedTerm cData4242 cData4 :=
  (.mul cData10840 cData4324)

def cData10842 : TypedTerm cData4242 cData4 :=
  (.add cData10839 cData10841)

def cData10843 : TypedTerm cData4242 cData5 :=
  (.pair cData10834 cData10842)

def cData10844 : TypedTerm cData5372 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData10845 : TypedTerm cData5372 cData11 :=
  (.snd cData10844)

def cData10846 : TypedTerm cData5372 cData10 :=
  (.snd cData10845)

def cData10847 : TypedTerm cData5372 cData9 :=
  (.snd cData10846)

def cData10848 : TypedTerm cData5372 cData8 :=
  (.bound (.succ .zero))

def cData10849 : TypedTerm cData5372 cData6 :=
  (.app cData10847 cData10848)

def cData10850 : TypedTerm cData5372 cData5 :=
  (.fst cData10846)

def cData10851 : TypedTerm cData5372 cData4 :=
  (.fst cData10850)

def cData10852 : TypedTerm cData5372 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData10853 : TypedTerm cData5372 cData4 :=
  (.fst cData10852)

def cData10854 : TypedTerm cData5372 cData4 :=
  (.star cData10853)

def cData10855 : TypedTerm cData5372 cData4 :=
  (.mul cData10851 cData10854)

def cData10856 : TypedTerm cData5372 cData4 :=
  (.star cData10851)

def cData10857 : TypedTerm cData5372 cData4 :=
  (.mul cData10853 cData10856)

def cData10858 : TypedTerm cData5372 cData4 :=
  (.neg cData10857)

def cData10859 : TypedTerm cData5372 cData4 :=
  (.add cData10855 cData10858)

def cData10860 : TypedTerm cData5372 cData4 :=
  (.snd cData10850)

def cData10861 : TypedTerm cData5372 cData4 :=
  (.snd cData10852)

def cData10862 : TypedTerm cData5372 cData4 :=
  (.star cData10861)

def cData10863 : TypedTerm cData5372 cData4 :=
  (.mul cData10860 cData10862)

def cData10864 : TypedTerm cData5372 cData4 :=
  (.star cData10860)

def cData10865 : TypedTerm cData5372 cData4 :=
  (.mul cData10861 cData10864)

def cData10866 : TypedTerm cData5372 cData4 :=
  (.neg cData10865)

def cData10867 : TypedTerm cData5372 cData4 :=
  (.add cData10863 cData10866)

def cData10868 : TypedTerm cData5372 cData4 :=
  (.add cData10859 cData10867)

def cData10869 : TypedTerm cData5372 cData4 :=
  (.add cData10859 cData10868)

def cData10870 : TypedTerm cData5372 cData4 :=
  (.star cData10869)

def cData10871 : TypedTerm cData5372 cData4 :=
  (.mul cData10870 cData5479)

def cData10872 : TypedTerm cData5372 cData4 :=
  (.mul cData10860 cData10854)

def cData10873 : TypedTerm cData5372 cData4 :=
  (.mul cData10861 cData10856)

def cData10874 : TypedTerm cData5372 cData4 :=
  (.neg cData10873)

def cData10875 : TypedTerm cData5372 cData4 :=
  (.add cData10872 cData10874)

def cData10876 : TypedTerm cData5372 cData4 :=
  (.star cData10875)

def cData10877 : TypedTerm cData5372 cData4 :=
  (.mul cData10876 cData5483)

def cData10878 : TypedTerm cData5372 cData4 :=
  (.add cData10871 cData10877)

def cData10879 : TypedTerm cData5372 cData4 :=
  (.mul cData10851 cData10862)

def cData10880 : TypedTerm cData5372 cData4 :=
  (.mul cData10853 cData10864)

def cData10881 : TypedTerm cData5372 cData4 :=
  (.neg cData10880)

def cData10882 : TypedTerm cData5372 cData4 :=
  (.add cData10879 cData10881)

def cData10883 : TypedTerm cData5372 cData4 :=
  (.star cData10882)

def cData10884 : TypedTerm cData5372 cData4 :=
  (.mul cData10883 cData5479)

def cData10885 : TypedTerm cData5372 cData4 :=
  (.add cData10867 cData10868)

def cData10886 : TypedTerm cData5372 cData4 :=
  (.star cData10885)

def cData10887 : TypedTerm cData5372 cData4 :=
  (.mul cData10886 cData5483)

def cData10888 : TypedTerm cData5372 cData4 :=
  (.add cData10884 cData10887)

def cData10889 : TypedTerm cData5372 cData5 :=
  (.pair cData10878 cData10888)

def cData10890 : TypedTerm cData5372 cData4 :=
  (.app cData10849 cData10889)

def cData10891 : TypedTerm cData4243 cData6 :=
  (.lam cData10890)

def cData10892 : TypedTerm cData4242 cData9 :=
  (.lam cData10891)

def cData10893 : TypedTerm cData4242 cData10 :=
  (.pair cData10843 cData10892)

def cData10894 : TypedTerm cData4242 cData11 :=
  (.pair cData4314 cData10893)

def cData10895 : TypedTerm cData4242 cData12 :=
  (.pair cData10815 cData10894)

def cData10896 : TypedTerm cData4242 cData105 :=
  (.pair cData10815 cData10895)

def cData10897 : TypedTerm cData4242 cData7 :=
  (.fst cData10896)

def cData10898 : TypedFormula cData4242 :=
  (.eq cData10897 cData10815)

def cData10899 : TypedTerm cData4242 cData12 :=
  (.snd cData10896)

def cData10900 : TypedTerm cData4242 cData7 :=
  (.fst cData10899)

def cData10901 : TypedFormula cData4242 :=
  (.eq cData10900 cData10897)

def cData10902 : TypedTerm cData4242 cData11 :=
  (.snd cData10899)

def cData10903 : TypedTerm cData4242 cData4 :=
  (.fst cData10902)

def cData10904 : TypedFormula cData4242 :=
  (.eq cData10903 cData4314)

def cData10905 : TypedTerm cData4242 cData10 :=
  (.snd cData10902)

def cData10906 : TypedTerm cData4242 cData5 :=
  (.fst cData10905)

def cData10907 : TypedFormula cData4242 :=
  (.eq cData10906 cData10843)

def cData10908 : TypedTerm cData4253 cData4 :=
  (.fst cData5925)

def cData10909 : TypedTerm cData4253 cData4 :=
  (.star cData10908)

def cData10910 : TypedTerm cData4253 cData4 :=
  (.mul cData4259 cData10909)

def cData10911 : TypedTerm cData4253 cData4 :=
  (.snd cData5925)

def cData10912 : TypedTerm cData4253 cData4 :=
  (.star cData10911)

def cData10913 : TypedTerm cData4253 cData4 :=
  (.mul cData4264 cData10912)

def cData10914 : TypedTerm cData4253 cData4 :=
  (.add cData10910 cData10913)

def cData10915 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData10914)

def cData10916 : TypedTerm cData4253 cData4 :=
  (.mul cData10915 cData10915)

def cData10917 : TypedTerm cData4253 cData4 :=
  (.mul cData10916 cData10915)

def cData10918 : TypedTerm cData4253 cData4 :=
  (.neg cData10914)

def cData10919 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData10918)

def cData10920 : TypedTerm cData4253 cData4 :=
  (.mul cData10919 cData10919)

def cData10921 : TypedTerm cData4253 cData4 :=
  (.mul cData10920 cData10919)

def cData10922 : TypedTerm cData4253 cData4 :=
  (.inv cData10921)

def cData10923 : TypedTerm cData4253 cData4 :=
  (.ite cData4256 cData10917 cData10922)

def cData10924 : TypedTerm cData4253 cData4 :=
  (.mul cData4255 cData10923)

def cData10925 : TypedTerm cData4251 cData4 :=
  (.sum cData4252 cData10924)

def cData10926 : TypedTerm cData4244 cData6 :=
  (.lam cData10925)

def cData10927 : TypedFormula cData4244 :=
  (.eq cData4502 cData10926)

def cData10928 : TypedFormula cData4244 :=
  (.imp cData4281 cData10927)

def cData10929 : TypedFormula cData4243 :=
  (.all cData16 cData10928)

def cData10930 : TypedFormula cData4242 :=
  (.all cData8 cData10929)

def cData10931 : TypedFormula cData4242 :=
  (.conj cData10907 cData10930)

def cData10932 : TypedFormula cData4242 :=
  (.conj cData10904 cData10931)

def cData10933 : TypedFormula cData4242 :=
  (.conj cData10901 cData10932)

def cData10934 : TypedFormula cData4242 :=
  (.conj cData10898 cData10933)

def cData10935 : TypedFormula cData4242 :=
  (.conj cData4344 cData10934)

def cProof118 : P :=
  (.hyp 0)

theorem cAccepted118 : checkTyped inferRule cData4242 cData5347 cData4344 cProof118 = true :=
  by decide +kernel

def cData10936 : TypedFormula cData4242 :=
  (.eq cData10815 cData10815)

def cData10937 : TypedFormula cData4242 :=
  (.imp cData10936 cData10898)

def cProof119 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0))))))))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0))))))))))))))

theorem cAccepted119 : checkTyped inferRule cData4242 cData5347 cData10937 cProof119 = true :=
  by decide +kernel

def cData10938 : TypedFormula cData4242 :=
  (.imp cData10936 cData10936)

def cProof120 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0))))))))))))))

theorem cAccepted120 : checkTyped inferRule cData4242 cData5347 cData10938 cProof120 = true :=
  by decide +kernel

def cProof121 : P :=
  .eqRefl

theorem cAccepted121 : checkTyped inferRule cData4242 cData5347 cData10936 cProof121 = true :=
  by decide +kernel

def cData10939 : Formula :=
  (.eq (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))))

def cProof122 : P :=
  (.impElim cData10939 cProof120 cProof121)

theorem cAccepted122 : checkTyped inferRule cData4242 cData5347 cData10936 cProof122 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData4242 cData5347 cData10936 cData10936 cData10939 cProof120 cProof121 (by rfl) cAccepted120 cAccepted121)

def cProof123 : P :=
  (.impElim cData10939 cProof119 cProof122)

theorem cAccepted123 : checkTyped inferRule cData4242 cData5347 cData10898 cProof123 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData4242 cData5347 cData10898 cData10936 cData10939 cProof119 cProof122 (by rfl) cAccepted119 cAccepted122)

def cData10940 : TypedFormula cData4242 :=
  (.imp cData10936 cData10901)

def cProof124 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.fst (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0)))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0)))))))))))))))))))

theorem cAccepted124 : checkTyped inferRule cData4242 cData5347 cData10940 cProof124 = true :=
  by decide +kernel

def cData10941 : TypedFormula cData4242 :=
  (.eq cData10897 cData10897)

def cData10942 : TypedFormula cData4242 :=
  (.imp cData10941 cData10936)

def cProof125 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0)))))))))))))))))))

theorem cAccepted125 : checkTyped inferRule cData4242 cData5347 cData10942 cProof125 = true :=
  by decide +kernel

def cProof126 : P :=
  .eqRefl

theorem cAccepted126 : checkTyped inferRule cData4242 cData5347 cData10941 cProof126 = true :=
  by decide +kernel

def cData10943 : Formula :=
  (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0))))))))))))) (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0))))))))))))))

def cProof127 : P :=
  (.impElim cData10943 cProof125 cProof126)

theorem cAccepted127 : checkTyped inferRule cData4242 cData5347 cData10936 cProof127 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData4242 cData5347 cData10936 cData10941 cData10943 cProof125 cProof126 (by rfl) cAccepted125 cAccepted126)
end Concise.NativeJointCompositionalCertificate
