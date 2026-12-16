import NativeJointCombinedCore
import NativeJointBooleanChecker

/-! Closed genuine inverse-law certificates using only the existing scalar
reflection rule. Every inverse cancellation retains an explicit nonzero guard;
there is no new inference rule and no positive-foundation rule in these trees. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeInverseCertificates
open NativeJointSyntax NativeJointExtensible
abbrev P := Proof NativeJointCombinedCore.RuleCode

def nonzero (a : Term) : Formula := .imp (.eq a .zero) .falsity

def inverseSentence : Formula := .all .scalar
  (.imp (nonzero (.bound 0))
    (.conj (.eq (.mul (.bound 0) (.inv (.bound 0))) .one)
      (.eq (.mul (.inv (.bound 0)) (.bound 0)) .one)))

def inverseCertificate : P := .allIntro (.impIntro (.conjIntro
  (.rule (.inl ⟨[.bound 0], [], [0],
    .ideal (.mul (.var 0) (.inv (.var 0))) .one [],
    .mul (.bound 0) (.inv (.bound 0)), .one⟩))
  (.rule (.inl ⟨[.bound 0], [], [0],
    .ideal (.mul (.inv (.var 0)) (.var 0)) .one [],
    .mul (.inv (.bound 0)) (.bound 0), .one⟩))))

def uniqueSentence : Formula := .all .scalar (.all .scalar
  (.imp (nonzero (.bound 1)) (.imp (.eq (.mul (.bound 1) (.bound 0)) .one)
    (.eq (.bound 0) (.inv (.bound 1))))))

def uniqueCertificate : P := .allIntro (.allIntro (.impIntro (.impIntro
  (.rule (.inl ⟨[.bound 1, .bound 0], [0], [1],
    .ideal (.var 1) (.inv (.var 0)) [.inv (.var 0)],
    .bound 0, .inv (.bound 1)⟩)))))

theorem inverse_accepted : NativeJointBooleanChecker.check NativeJointCombinedCore.inferRule
    inverseCertificate inverseSentence = true := by decide

theorem unique_accepted : NativeJointBooleanChecker.check NativeJointCombinedCore.inferRule
    uniqueCertificate uniqueSentence = true := by decide

end Concise.NativeInverseCertificates
