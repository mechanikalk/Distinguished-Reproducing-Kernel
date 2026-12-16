import NativeJointCompositionalChunk012

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof208 : P :=
  (.allIntro cProof207)

theorem cAccepted208 : checkTyped inferRule cData4243 cData5529 cData10929 cProof208 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4243 cData5529 (.list (.prod .scalar (.prod .scalar .scalar))) cData10928 cProof207 cAccepted207)

def cProof209 : P :=
  (.allIntro cProof208)

theorem cAccepted209 : checkTyped inferRule cData4242 cData5347 cData10930 cProof209 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4242 cData5347 .index cData10929 cProof208 cAccepted208)

def cProof210 : P :=
  (.conjIntro cProof138 cProof209)

theorem cAccepted210 : checkTyped inferRule cData4242 cData5347 cData10931 cProof210 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData10907 cData10930 cProof138 cProof209 cAccepted138 cAccepted209)

def cProof211 : P :=
  (.conjIntro cProof133 cProof210)

theorem cAccepted211 : checkTyped inferRule cData4242 cData5347 cData10932 cProof211 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData10904 cData10931 cProof133 cProof210 cAccepted133 cAccepted210)

def cProof212 : P :=
  (.conjIntro cProof128 cProof211)

theorem cAccepted212 : checkTyped inferRule cData4242 cData5347 cData10933 cProof212 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData10901 cData10932 cProof128 cProof211 cAccepted128 cAccepted211)

def cProof213 : P :=
  (.conjIntro cProof123 cProof212)

theorem cAccepted213 : checkTyped inferRule cData4242 cData5347 cData10934 cProof213 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData10898 cData10933 cProof123 cProof212 cAccepted123 cAccepted212)

def cProof214 : P :=
  (.conjIntro cProof118 cProof213)

theorem cAccepted214 : checkTyped inferRule cData4242 cData5347 cData10935 cProof214 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData4344 cData10934 cProof118 cProof213 cAccepted118 cAccepted213)

def cData11048 : Σ a, TypedTerm cData4242 a :=
  ⟨(.prod .scalar .scalar), cData4331⟩

def cProof215 : P :=
  (.exIntro cData5533 cProof214)

theorem cAccepted215 : checkTyped inferRule cData4242 cData5347 cData5020 cProof215 = true :=
  (NativeJointStructuralComposition.exIntro inferRule cData4242 cData5347 (.prod .scalar .scalar) cData5019 cData5533 cData11048 cData4331 cProof214 (by rfl) (by rfl) cAccepted214)

def cProof216 : P :=
  (.conjIntro cProof117 cProof215)

theorem cAccepted216 : checkTyped inferRule cData4242 cData5347 cData5021 cProof216 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData4330 cData5020 cProof117 cProof215 cAccepted117 cAccepted215)

def cProof217 : P :=
  (.conjIntro cProof116 cProof216)

theorem cAccepted217 : checkTyped inferRule cData4242 cData5347 cData5022 cProof217 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData4242 cData5347 cData4505 cData5021 cProof116 cProof216 cAccepted116 cAccepted216)

def cProof218 : P :=
  (.impIntro cProof217)

theorem cAccepted218 : checkTyped inferRule cData4242 cData5346 cData5023 cProof218 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData4242 cData5346 cData4344 cData5022 cProof217 cAccepted217)

def cProof219 : P :=
  (.impIntro cProof218)

theorem cAccepted219 : checkTyped inferRule cData4242 cData5345 cData5024 cProof219 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData4242 cData5345 cData4330 cData5023 cProof218 cAccepted218)

def cProof220 : P :=
  (.impIntro cProof219)

theorem cAccepted220 : checkTyped inferRule cData4242 cData5344 cData5025 cProof220 = true :=
  (NativeJointStructuralComposition.impIntro inferRule cData4242 cData5344 cData4283 cData5024 cProof219 cAccepted219)

def cProof221 : P :=
  (.allIntro cProof220)

theorem cAccepted221 : checkTyped inferRule cData4241 cData5278 cData5026 cProof221 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4241 cData5278 (.prod .scalar .scalar) cData5025 cProof220 cAccepted220)

def cProof222 : P :=
  (.allIntro cProof221)

theorem cAccepted222 : checkTyped inferRule cData4240 cData5160 cData5027 cProof222 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData4240 cData5160 (.prod (.arrow (.prod .scalar .scalar) (.arrow (.prod .scalar .scalar) .scalar)) (.prod .scalar (.prod (.prod .scalar .scalar) (.arrow .index (.arrow (.prod .scalar .scalar) .scalar))))) cData5026 cProof221 cAccepted221)

def cProof223 : P :=
  (.allIntro cProof222)

theorem cAccepted223 : checkTyped inferRule cData59 cData1329 cData5028 cProof223 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData59 cData1329 .boolean cData5027 cProof222 cAccepted222)
end Concise.NativeJointCompositionalCertificate
