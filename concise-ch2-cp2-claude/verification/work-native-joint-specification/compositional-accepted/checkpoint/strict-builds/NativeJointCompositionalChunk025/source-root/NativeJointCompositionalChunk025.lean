import NativeJointCompositionalChunk024

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof400 : P :=
  (.allIntro cProof399)

theorem cAccepted400 : checkTyped inferRule cData32492 cData33298 cData32859 cProof400 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData32492 cData33298 .scalar cData32858 cProof399 cAccepted399)

def cProof401 : P :=
  (.allIntro cProof400)

theorem cAccepted401 : checkTyped inferRule cData28802 cData32326 cData32860 cProof401 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28802 cData32326 .scalar cData32859 cProof400 cAccepted400)

def cProof402 : P :=
  (.impElim cData10491 cProof392 cProof401)

theorem cAccepted402 : checkTyped inferRule cData28802 cData32326 cData32850 cProof402 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32850 cData32860 cData10491 cProof392 cProof401 (by rfl) cAccepted392 cAccepted401)

def cData35332 : Σ a, TypedTerm cData28802 a :=
  ⟨.boolean, cData28821⟩

def cProof403 : P :=
  (.allElim .boolean cData10493 cData10494 cProof402)

theorem cAccepted403 : checkTyped inferRule cData28802 cData32326 cData32773 cProof403 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .boolean cData10493 cData10494 cData32773 cData32849 cData35332 cData28821 cProof402 (by rfl) (by rfl) (by rfl) cAccepted402 (by rfl))

def cData35333 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData28805⟩

def cProof404 : P :=
  (.allElim .scalar cData10496 cData10497 cProof403)

theorem cAccepted404 : checkTyped inferRule cData28802 cData32326 cData32701 cProof404 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10496 cData10497 cData32701 cData32772 cData35333 cData28805 cProof403 (by rfl) (by rfl) (by rfl) cAccepted403 (by rfl))

def cData35334 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData28809⟩

def cProof405 : P :=
  (.allElim .scalar cData10499 cData10500 cProof404)

theorem cAccepted405 : checkTyped inferRule cData28802 cData32326 cData32630 cProof405 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10499 cData10500 cData32630 cData32700 cData35334 cData28809 cProof404 (by rfl) (by rfl) (by rfl) cAccepted404 (by rfl))

def cData35335 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData28813⟩

def cProof406 : P :=
  (.allElim .scalar cData10502 cData10503 cProof405)

theorem cAccepted406 : checkTyped inferRule cData28802 cData32326 cData32560 cProof406 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10502 cData10503 cData32560 cData32629 cData35335 cData28813 cProof405 (by rfl) (by rfl) (by rfl) cAccepted405 (by rfl))

def cData35336 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData28815⟩

def cProof407 : P :=
  (.allElim .scalar cData10505 cData10506 cProof406)

theorem cAccepted407 : checkTyped inferRule cData28802 cData32326 cData32491 cProof407 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 .scalar cData10505 cData10506 cData32491 cData32559 cData35336 cData28815 cProof406 (by rfl) (by rfl) (by rfl) cAccepted406 (by rfl))

def cData35337 : Σ a, TypedTerm cData28802 a :=
  ⟨(.prod .scalar .scalar), cData28823⟩

def cProof408 : P :=
  (.allElim (.prod .scalar .scalar) cData10508 cData10509 cProof407)

theorem cAccepted408 : checkTyped inferRule cData28802 cData32326 cData32435 cProof408 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 (.prod .scalar .scalar) cData10508 cData10509 cData32435 cData32490 cData35337 cData28823 cProof407 (by rfl) (by rfl) (by rfl) cAccepted407 (by rfl))

def cData35338 : Σ a, TypedTerm cData28802 a :=
  ⟨(.prod .scalar .scalar), cData28806⟩

def cProof409 : P :=
  (.allElim (.prod .scalar .scalar) cData10511 cData10512 cProof408)

theorem cAccepted409 : checkTyped inferRule cData28802 cData32326 cData32376 cProof409 = true :=
  (NativeJointStructuralComposition.allElim inferRule cData28802 cData32326 (.prod .scalar .scalar) cData10511 cData10512 cData32376 cData32434 cData35338 cData28806 cProof408 (by rfl) (by rfl) (by rfl) cAccepted408 (by rfl))

def cData35339 : TypedFormula cData28802 :=
  (.eq cData32373 cData32373)

def cProof410 : P :=
  .eqRefl

theorem cAccepted410 : checkTyped inferRule cData28802 cData32326 cData35339 cProof410 = true :=
  by decide +kernel

def cData35340 : TypedTerm cData32492 cData15 :=
  (.bound (.succ .zero))

def cData35341 : TypedTerm cData32492 cData4 :=
  (.fst cData35340)

def cData35342 : TypedTerm cData32492 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData35343 : TypedTerm cData32492 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData35344 : TypedTerm cData32492 cData4 :=
  (.fst cData35343)

def cData35345 : TypedTerm cData32492 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData35346 : TypedTerm cData32492 cData5 :=
  (.snd cData35340)

def cData35347 : TypedTerm cData32492 cData4 :=
  (.fst cData35346)

def cData35348 : TypedTerm cData32492 cData4 :=
  (.mul cData35345 cData35347)

def cData35349 : TypedTerm cData32492 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData35350 : TypedTerm cData32492 cData4 :=
  (.snd cData35346)

def cData35351 : TypedTerm cData32492 cData4 :=
  (.mul cData35349 cData35350)

def cData35352 : TypedTerm cData32492 cData4 :=
  (.add cData35348 cData35351)

def cData35353 : TypedTerm cData32492 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData35354 : TypedTerm cData32492 cData4 :=
  (.mul cData35353 cData35347)

def cData35355 : TypedTerm cData32492 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData35356 : TypedTerm cData32492 cData4 :=
  (.mul cData35355 cData35350)

def cData35357 : TypedTerm cData32492 cData4 :=
  (.add cData35354 cData35356)

def cData35358 : TypedTerm cData32492 cData5 :=
  (.pair cData35352 cData35357)

def cData35359 : TypedTerm cData32492 cData4 :=
  (.fst cData35358)

def cData35360 : TypedTerm cData32492 cData4 :=
  (.star cData35359)

def cData35361 : TypedTerm cData32492 cData4 :=
  (.mul cData35344 cData35360)

def cData35362 : TypedTerm cData32492 cData4 :=
  (.snd cData35343)

def cData35363 : TypedTerm cData32492 cData4 :=
  (.snd cData35358)

def cData35364 : TypedTerm cData32492 cData4 :=
  (.star cData35363)

def cData35365 : TypedTerm cData32492 cData4 :=
  (.mul cData35362 cData35364)

def cData35366 : TypedTerm cData32492 cData4 :=
  (.add cData35361 cData35365)

def cData35367 : TypedTerm cData32492 cData4 :=
  (.add cData32948 cData35366)

def cData35368 : TypedTerm cData32492 cData4 :=
  (.mul cData35367 cData35367)

def cData35369 : TypedTerm cData32492 cData4 :=
  (.mul cData35368 cData35367)

def cData35370 : TypedTerm cData32492 cData4 :=
  (.neg cData35366)

def cData35371 : TypedTerm cData32492 cData4 :=
  (.add cData32948 cData35370)

def cData35372 : TypedTerm cData32492 cData4 :=
  (.mul cData35371 cData35371)

def cData35373 : TypedTerm cData32492 cData4 :=
  (.mul cData35372 cData35371)

def cData35374 : TypedTerm cData32492 cData4 :=
  (.inv cData35373)

def cData35375 : TypedTerm cData32492 cData4 :=
  (.ite cData35342 cData35369 cData35374)

def cData35376 : TypedTerm cData32492 cData4 :=
  (.mul cData35341 cData35375)

def cData35377 : TypedTerm cData32492 cData4 :=
  (.bound .zero)

def cData35378 : TypedTerm cData32492 cData4 :=
  (.mul cData35341 cData35377)

def cData35379 : TypedFormula cData32492 :=
  (.eq cData35376 cData35378)

def cData35380 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData32372⟩

def cData35381 : Σ a, TypedTerm cData28802 a :=
  ⟨.scalar, cData28866⟩

def cProof411 : P :=
  (.eqSubst .scalar cData10514 cData10515 cData10516 cProof409 cProof410)

theorem cAccepted411 : checkTyped inferRule cData28802 cData32326 cData32374 cProof411 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData28802 cData32326 .scalar cData10514 cData10515 cData10516 cData32374 cData35379 cData35380 cData35381 cData32372 cData28866 cProof409 cProof410 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted409 cAccepted410 (by rfl))

def cProof412 : P :=
  (.impElim cData10559 cProof381 cProof411)

theorem cAccepted412 : checkTyped inferRule cData28802 cData32326 cData32355 cProof412 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData32355 cData32374 cData10559 cProof381 cProof411 (by rfl) cAccepted381 cAccepted411)

def cProof413 : P :=
  (.impElim cData10560 cProof380 cProof412)

theorem cAccepted413 : checkTyped inferRule cData28802 cData32326 cData31888 cProof413 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28802 cData32326 cData31888 cData32355 cData10560 cProof380 cProof412 (by rfl) cAccepted380 cAccepted412)

def cProof414 : P :=
  (.allIntro cProof413)

theorem cAccepted414 : checkTyped inferRule cData28800 cData31865 cData31889 cProof414 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData28800 cData31865 (.prod .scalar (.prod .scalar .scalar)) cData31888 cProof413 cAccepted413)

def cProof415 : P :=
  (.impElim cData10561 cProof379 cProof414)

theorem cAccepted415 : checkTyped inferRule cData28800 cData31865 cData31887 cProof415 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData28800 cData31865 cData31887 cData31889 cData10561 cProof379 cProof414 (by rfl) cAccepted379 cAccepted414)
end Concise.NativeJointCompositionalCertificate
