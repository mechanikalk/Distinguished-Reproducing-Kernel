import NativeJointCompositionalChunk010

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof176 : P :=
  (.allElim (.prod .scalar .scalar) cData405 cData406 cProof175)

theorem cAccepted176 : checkTyped inferRule cData277 cData284 cData290 cProof176 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData277 cData284 (.prod .scalar .scalar) cData405 cData406 cData290 cData402 cData404 cData403 cProof175 (by rfl) (by rfl) (by rfl) cAccepted175 (by rfl))

def cProof177 : P :=
  .eqRefl

theorem cAccepted177 : checkTyped inferRule cData277 cData284 cData407 cProof177 = true :=
  by decide +kernel

def cProof178 : P :=
  (.eqSubst .scalar cData408 cData409 cData410 cProof176 cProof177)

theorem cAccepted178 : checkTyped inferRule cData277 cData284 cData289 cProof178 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData277 cData284 .scalar cData408 cData409 cData410 cData289 cData411 cData413 cData415 cData412 cData414 cProof176 cProof177 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted176 cAccepted177 (by rfl))

def cProof179 : P :=
  (.impElim cData416 cProof148 cProof178)

theorem cAccepted179 : checkTyped inferRule cData277 cData284 cData287 cProof179 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData277 cData284 cData287 cData289 cData416 cProof148 cProof178 (by rfl) cAccepted148 cAccepted178)

def cProof180 : P :=
  (.impElim cData417 cProof147 cProof179)

theorem cAccepted180 : checkTyped inferRule cData277 cData284 cData285 cProof180 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData277 cData284 cData285 cData287 cData417 cProof147 cProof179 (by rfl) cAccepted147 cAccepted179)

def cProof181 : P :=
  (.allIntro cProof180)

theorem cAccepted181 : checkTyped inferRule cData264 cData271 cData276 cProof181 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData264 cData271 (.prod .scalar (.prod .scalar .scalar)) cData285 cProof180 cAccepted180)

def cProof182 : P :=
  (.impElim cData418 cProof146 cProof181)

theorem cAccepted182 : checkTyped inferRule cData264 cData271 cData274 cProof182 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData264 cData271 cData274 cData276 cData418 cProof146 cProof181 (by rfl) cAccepted146 cAccepted181)

def cProof183 : P :=
  (.eqTrans cData423 cProof145 cProof182)

theorem cAccepted183 : checkTyped inferRule cData264 cData271 cData272 cProof183 = true :=
  (NativeJointStructuralComposition.eqTrans inferRule cData264 cData271 .scalar cData419 cData420 cData421 cData423 cData422 cProof145 cProof182 (by rfl) (by rfl) cAccepted145 cAccepted182)

def cProof184 : P :=
  (.allIntro cProof183)

theorem cAccepted184 : checkTyped inferRule cData255 cData262 cData263 cProof184 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData255 cData262 (.list (.prod .scalar (.prod .scalar .scalar))) cData272 cProof183 cAccepted183)

def cProof185 : P :=
  (.allIntro cProof184)

theorem cAccepted185 : checkTyped inferRule cData246 cData253 cData254 cProof185 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData246 cData253 (.prod .scalar .scalar) cData263 cProof184 cAccepted184)

def cProof186 : P :=
  (.allIntro cProof185)

theorem cAccepted186 : checkTyped inferRule cData237 cData244 cData245 cProof186 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData237 cData244 .scalar cData254 cProof185 cAccepted185)

def cProof187 : P :=
  (.allIntro cProof186)

theorem cAccepted187 : checkTyped inferRule cData228 cData235 cData236 cProof187 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData228 cData235 .scalar cData245 cProof186 cAccepted186)

def cProof188 : P :=
  (.allIntro cProof187)

theorem cAccepted188 : checkTyped inferRule cData219 cData226 cData227 cProof188 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData219 cData226 .scalar cData236 cProof187 cAccepted187)

def cProof189 : P :=
  (.allIntro cProof188)

theorem cAccepted189 : checkTyped inferRule cData210 cData217 cData218 cProof189 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData210 cData217 .scalar cData227 cProof188 cAccepted188)

def cProof190 : P :=
  (.allIntro cProof189)

theorem cAccepted190 : checkTyped inferRule cData189 cData196 cData209 cProof190 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData189 cData196 .boolean cData218 cProof189 cAccepted189)

def cProof191 : P :=
  (.allElim .boolean cData426 cData385 cProof190)

theorem cAccepted191 : checkTyped inferRule cData189 cData196 cData208 cProof191 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData189 cData196 .boolean cData426 cData385 cData208 cData218 cData425 cData424 cProof190 (by rfl) (by rfl) (by rfl) cAccepted190 (by rfl))
end Concise.NativeJointCompositionalCertificate
