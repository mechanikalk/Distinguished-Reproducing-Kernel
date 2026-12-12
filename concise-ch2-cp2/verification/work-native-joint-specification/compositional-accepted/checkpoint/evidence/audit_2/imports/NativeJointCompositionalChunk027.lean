import NativeJointCompositionalChunk026

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cProof432 : P :=
  (.impElim cData10584 cProof377 cProof431)

theorem cAccepted432 : checkTyped inferRule cData13748 cData28079 cData28192 cProof432 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13748 cData28079 cData28192 cData28211 cData10584 cProof377 cProof431 (by rfl) cAccepted377 cAccepted431)

def cProof433 : P :=
  (.impElim cData10585 cProof376 cProof432)

theorem cAccepted433 : checkTyped inferRule cData13748 cData28079 cData28167 cProof433 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13748 cData28079 cData28167 cData28192 cData10585 cProof376 cProof432 (by rfl) cAccepted376 cAccepted432)

def cProof434 : P :=
  (.funExt cProof433)

theorem cAccepted434 : checkTyped inferRule cData13741 cData27436 cData27754 cProof434 = true :=
  (NativeJointStructuralComposition.funExt inferRule cData13741 cData27436 cData27753 cData27669 cProof433 cAccepted433)

def cData35391 : List Ty :=
  [cData6, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35392 : List Ty :=
  [cData5, cData6, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35393 : TypedTerm cData35392 cData6 :=
  (.bound (.succ .zero))

def cData35394 : TypedTerm cData35392 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData35395 : TypedTerm cData35392 cData11 :=
  (.snd cData35394)

def cData35396 : TypedTerm cData35392 cData10 :=
  (.snd cData35395)

def cData35397 : TypedTerm cData35392 cData5 :=
  (.fst cData35396)

def cData35398 : TypedTerm cData35392 cData4 :=
  (.fst cData35397)

def cData35399 : TypedTerm cData35392 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData35400 : TypedTerm cData35392 cData4 :=
  (.fst cData35399)

def cData35401 : TypedTerm cData35392 cData4 :=
  (.star cData35400)

def cData35402 : TypedTerm cData35392 cData4 :=
  (.mul cData35398 cData35401)

def cData35403 : TypedTerm cData35392 cData4 :=
  (.star cData35398)

def cData35404 : TypedTerm cData35392 cData4 :=
  (.mul cData35400 cData35403)

def cData35405 : TypedTerm cData35392 cData4 :=
  (.neg cData35404)

def cData35406 : TypedTerm cData35392 cData4 :=
  (.add cData35402 cData35405)

def cData35407 : TypedTerm cData35392 cData4 :=
  (.snd cData35397)

def cData35408 : TypedTerm cData35392 cData4 :=
  (.snd cData35399)

def cData35409 : TypedTerm cData35392 cData4 :=
  (.star cData35408)

def cData35410 : TypedTerm cData35392 cData4 :=
  (.mul cData35407 cData35409)

def cData35411 : TypedTerm cData35392 cData4 :=
  (.star cData35407)

def cData35412 : TypedTerm cData35392 cData4 :=
  (.mul cData35408 cData35411)

def cData35413 : TypedTerm cData35392 cData4 :=
  (.neg cData35412)

def cData35414 : TypedTerm cData35392 cData4 :=
  (.add cData35410 cData35413)

def cData35415 : TypedTerm cData35392 cData4 :=
  (.add cData35406 cData35414)

def cData35416 : TypedTerm cData35392 cData4 :=
  (.add cData35406 cData35415)

def cData35417 : TypedTerm cData35392 cData4 :=
  (.star cData35416)

def cData35418 : TypedTerm cData35392 cData5 :=
  (.bound .zero)

def cData35419 : TypedTerm cData35392 cData4 :=
  (.fst cData35418)

def cData35420 : TypedTerm cData35392 cData4 :=
  (.mul cData35417 cData35419)

def cData35421 : TypedTerm cData35392 cData4 :=
  (.mul cData35407 cData35401)

def cData35422 : TypedTerm cData35392 cData4 :=
  (.mul cData35408 cData35403)

def cData35423 : TypedTerm cData35392 cData4 :=
  (.neg cData35422)

def cData35424 : TypedTerm cData35392 cData4 :=
  (.add cData35421 cData35423)

def cData35425 : TypedTerm cData35392 cData4 :=
  (.star cData35424)

def cData35426 : TypedTerm cData35392 cData4 :=
  (.snd cData35418)

def cData35427 : TypedTerm cData35392 cData4 :=
  (.mul cData35425 cData35426)

def cData35428 : TypedTerm cData35392 cData4 :=
  (.add cData35420 cData35427)

def cData35429 : TypedTerm cData35392 cData4 :=
  (.mul cData35398 cData35409)

def cData35430 : TypedTerm cData35392 cData4 :=
  (.mul cData35400 cData35411)

def cData35431 : TypedTerm cData35392 cData4 :=
  (.neg cData35430)

def cData35432 : TypedTerm cData35392 cData4 :=
  (.add cData35429 cData35431)

def cData35433 : TypedTerm cData35392 cData4 :=
  (.star cData35432)

def cData35434 : TypedTerm cData35392 cData4 :=
  (.mul cData35433 cData35419)

def cData35435 : TypedTerm cData35392 cData4 :=
  (.add cData35414 cData35415)

def cData35436 : TypedTerm cData35392 cData4 :=
  (.star cData35435)

def cData35437 : TypedTerm cData35392 cData4 :=
  (.mul cData35436 cData35426)

def cData35438 : TypedTerm cData35392 cData4 :=
  (.add cData35434 cData35437)

def cData35439 : TypedTerm cData35392 cData5 :=
  (.pair cData35428 cData35438)

def cData35440 : TypedTerm cData35392 cData4 :=
  (.app cData35393 cData35439)

def cData35441 : TypedTerm cData35391 cData6 :=
  (.lam cData35440)

def cData35442 : TypedTerm cData35392 cData16 :=
  (.bound (.succ (.succ .zero)))

def cData35443 : List Ty :=
  [cData15, cData5, cData6, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35444 : TypedTerm cData35443 cData15 :=
  (.bound .zero)

def cData35445 : TypedTerm cData35443 cData4 :=
  (.fst cData35444)

def cData35446 : TypedTerm cData35443 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData35447 : TypedTerm cData35443 cData11 :=
  (.snd cData35446)

def cData35448 : TypedTerm cData35443 cData10 :=
  (.snd cData35447)

def cData35449 : TypedTerm cData35443 cData5 :=
  (.fst cData35448)

def cData35450 : TypedTerm cData35443 cData4 :=
  (.fst cData35449)

def cData35451 : TypedTerm cData35443 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData35452 : TypedTerm cData35443 cData4 :=
  (.fst cData35451)

def cData35453 : TypedTerm cData35443 cData4 :=
  (.star cData35452)

def cData35454 : TypedTerm cData35443 cData4 :=
  (.mul cData35450 cData35453)

def cData35455 : TypedTerm cData35443 cData4 :=
  (.star cData35450)

def cData35456 : TypedTerm cData35443 cData4 :=
  (.mul cData35452 cData35455)

def cData35457 : TypedTerm cData35443 cData4 :=
  (.neg cData35456)

def cData35458 : TypedTerm cData35443 cData4 :=
  (.add cData35454 cData35457)

def cData35459 : TypedTerm cData35443 cData4 :=
  (.snd cData35449)

def cData35460 : TypedTerm cData35443 cData4 :=
  (.snd cData35451)

def cData35461 : TypedTerm cData35443 cData4 :=
  (.star cData35460)

def cData35462 : TypedTerm cData35443 cData4 :=
  (.mul cData35459 cData35461)

def cData35463 : TypedTerm cData35443 cData4 :=
  (.star cData35459)

def cData35464 : TypedTerm cData35443 cData4 :=
  (.mul cData35460 cData35463)

def cData35465 : TypedTerm cData35443 cData4 :=
  (.neg cData35464)

def cData35466 : TypedTerm cData35443 cData4 :=
  (.add cData35462 cData35465)

def cData35467 : TypedTerm cData35443 cData4 :=
  (.add cData35458 cData35466)

def cData35468 : TypedTerm cData35443 cData4 :=
  (.add cData35458 cData35467)

def cData35469 : TypedTerm cData35443 cData5 :=
  (.snd cData35444)

def cData35470 : TypedTerm cData35443 cData4 :=
  (.fst cData35469)

def cData35471 : TypedTerm cData35443 cData4 :=
  (.mul cData35468 cData35470)

def cData35472 : TypedTerm cData35443 cData4 :=
  (.mul cData35450 cData35461)

def cData35473 : TypedTerm cData35443 cData4 :=
  (.mul cData35452 cData35463)

def cData35474 : TypedTerm cData35443 cData4 :=
  (.neg cData35473)

def cData35475 : TypedTerm cData35443 cData4 :=
  (.add cData35472 cData35474)

def cData35476 : TypedTerm cData35443 cData4 :=
  (.snd cData35469)

def cData35477 : TypedTerm cData35443 cData4 :=
  (.mul cData35475 cData35476)

def cData35478 : TypedTerm cData35443 cData4 :=
  (.add cData35471 cData35477)

def cData35479 : TypedTerm cData35443 cData4 :=
  (.mul cData35459 cData35453)

def cData35480 : TypedTerm cData35443 cData4 :=
  (.mul cData35460 cData35455)

def cData35481 : TypedTerm cData35443 cData4 :=
  (.neg cData35480)

def cData35482 : TypedTerm cData35443 cData4 :=
  (.add cData35479 cData35481)

def cData35483 : TypedTerm cData35443 cData4 :=
  (.mul cData35482 cData35470)

def cData35484 : TypedTerm cData35443 cData4 :=
  (.add cData35466 cData35467)

def cData35485 : TypedTerm cData35443 cData4 :=
  (.mul cData35484 cData35476)

def cData35486 : TypedTerm cData35443 cData4 :=
  (.add cData35483 cData35485)

def cData35487 : TypedTerm cData35443 cData5 :=
  (.pair cData35478 cData35486)

def cData35488 : TypedTerm cData35443 cData15 :=
  (.pair cData35445 cData35487)

def cData35489 : TypedTerm cData35392 cData16 :=
  (.map cData35442 cData35488)

def cData35490 : TypedTerm cData35443 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData35491 : TypedTerm cData35443 cData4 :=
  .one

def cData35492 : TypedTerm cData35443 cData5 :=
  (.bound (.succ .zero))

def cData35493 : TypedTerm cData35443 cData4 :=
  (.fst cData35492)

def cData35494 : TypedTerm cData35443 cData4 :=
  (.star cData35470)

def cData35495 : TypedTerm cData35443 cData4 :=
  (.mul cData35493 cData35494)

def cData35496 : TypedTerm cData35443 cData4 :=
  (.snd cData35492)

def cData35497 : TypedTerm cData35443 cData4 :=
  (.star cData35476)

def cData35498 : TypedTerm cData35443 cData4 :=
  (.mul cData35496 cData35497)

def cData35499 : TypedTerm cData35443 cData4 :=
  (.add cData35495 cData35498)

def cData35500 : TypedTerm cData35443 cData4 :=
  (.add cData35491 cData35499)

def cData35501 : TypedTerm cData35443 cData4 :=
  (.mul cData35500 cData35500)

def cData35502 : TypedTerm cData35443 cData4 :=
  (.mul cData35501 cData35500)

def cData35503 : TypedTerm cData35443 cData4 :=
  (.neg cData35499)

def cData35504 : TypedTerm cData35443 cData4 :=
  (.add cData35491 cData35503)

def cData35505 : TypedTerm cData35443 cData4 :=
  (.mul cData35504 cData35504)

def cData35506 : TypedTerm cData35443 cData4 :=
  (.mul cData35505 cData35504)

def cData35507 : TypedTerm cData35443 cData4 :=
  (.inv cData35506)

def cData35508 : TypedTerm cData35443 cData4 :=
  (.ite cData35490 cData35502 cData35507)

def cData35509 : TypedTerm cData35443 cData4 :=
  (.mul cData35445 cData35508)

def cData35510 : TypedTerm cData35392 cData4 :=
  (.sum cData35489 cData35509)

def cData35511 : TypedTerm cData35391 cData6 :=
  (.lam cData35510)

def cData35512 : TypedFormula cData35391 :=
  (.eq cData35441 cData35511)

def cData35513 : Σ a, TypedTerm cData13741 a :=
  ⟨(.arrow (.prod .scalar .scalar) .scalar), cData25980⟩

def cData35514 : Σ a, TypedTerm cData13741 a :=
  ⟨(.arrow (.prod .scalar .scalar) .scalar), cData25975⟩

def cProof435 : P :=
  (.eqSubst (.arrow (.prod .scalar .scalar) .scalar) cData10586 cData10587 cData10588 cProof375 cProof434)

theorem cAccepted435 : checkTyped inferRule cData13741 cData27436 cData27719 cProof435 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData13741 cData27436 (.arrow (.prod .scalar .scalar) .scalar) cData10586 cData10587 cData10588 cData27719 cData35512 cData35513 cData35514 cData25980 cData25975 cProof375 cProof434 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted375 cAccepted434 (by rfl))

def cProof436 : P :=
  (.impElim cData10713 cProof373 cProof435)

theorem cAccepted436 : checkTyped inferRule cData13741 cData27436 cData27719 cProof436 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13741 cData27436 cData27719 cData27719 cData10713 cProof373 cProof435 (by rfl) cAccepted373 cAccepted435)

def cProof437 : P :=
  (.impElim cData10713 cProof372 cProof436)

theorem cAccepted437 : checkTyped inferRule cData13741 cData27436 cData27670 cProof437 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData13741 cData27436 cData27670 cData27719 cData10713 cProof372 cProof436 (by rfl) cAccepted372 cAccepted436)

def cData35515 : TypedTerm cData13741 cData16 :=
  (.bound .zero)

def cData35516 : List Ty :=
  [cData15, cData16, cData8, cData5, cData12, cData2, cData105, cData5, cData12, cData2]

def cData35517 : TypedTerm cData35516 cData15 :=
  (.bound .zero)

def cData35518 : TypedTerm cData35516 cData4 :=
  (.fst cData35517)

def cData35519 : TypedTerm cData35516 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData35520 : TypedTerm cData35516 cData11 :=
  (.snd cData35519)

def cData35521 : TypedTerm cData35516 cData10 :=
  (.snd cData35520)

def cData35522 : TypedTerm cData35516 cData5 :=
  (.fst cData35521)

def cData35523 : TypedTerm cData35516 cData4 :=
  (.fst cData35522)

def cData35524 : TypedTerm cData35516 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData35525 : TypedTerm cData35516 cData4 :=
  (.fst cData35524)

def cData35526 : TypedTerm cData35516 cData4 :=
  (.star cData35525)

def cData35527 : TypedTerm cData35516 cData4 :=
  (.mul cData35523 cData35526)

def cData35528 : TypedTerm cData35516 cData4 :=
  (.star cData35523)

def cData35529 : TypedTerm cData35516 cData4 :=
  (.mul cData35525 cData35528)

def cData35530 : TypedTerm cData35516 cData4 :=
  (.neg cData35529)

def cData35531 : TypedTerm cData35516 cData4 :=
  (.add cData35527 cData35530)

def cData35532 : TypedTerm cData35516 cData4 :=
  (.snd cData35522)

def cData35533 : TypedTerm cData35516 cData4 :=
  (.snd cData35524)

def cData35534 : TypedTerm cData35516 cData4 :=
  (.star cData35533)

def cData35535 : TypedTerm cData35516 cData4 :=
  (.mul cData35532 cData35534)

def cData35536 : TypedTerm cData35516 cData4 :=
  (.star cData35532)

def cData35537 : TypedTerm cData35516 cData4 :=
  (.mul cData35533 cData35536)

def cData35538 : TypedTerm cData35516 cData4 :=
  (.neg cData35537)

def cData35539 : TypedTerm cData35516 cData4 :=
  (.add cData35535 cData35538)

def cData35540 : TypedTerm cData35516 cData4 :=
  (.add cData35531 cData35539)

def cData35541 : TypedTerm cData35516 cData4 :=
  (.add cData35531 cData35540)

def cData35542 : TypedTerm cData35516 cData5 :=
  (.snd cData35517)

def cData35543 : TypedTerm cData35516 cData4 :=
  (.fst cData35542)

def cData35544 : TypedTerm cData35516 cData4 :=
  (.mul cData35541 cData35543)

def cData35545 : TypedTerm cData35516 cData4 :=
  (.mul cData35523 cData35534)

def cData35546 : TypedTerm cData35516 cData4 :=
  (.mul cData35525 cData35536)

def cData35547 : TypedTerm cData35516 cData4 :=
  (.neg cData35546)

def cData35548 : TypedTerm cData35516 cData4 :=
  (.add cData35545 cData35547)

def cData35549 : TypedTerm cData35516 cData4 :=
  (.snd cData35542)

def cData35550 : TypedTerm cData35516 cData4 :=
  (.mul cData35548 cData35549)

def cData35551 : TypedTerm cData35516 cData4 :=
  (.add cData35544 cData35550)

def cData35552 : TypedTerm cData35516 cData4 :=
  (.mul cData35532 cData35526)

def cData35553 : TypedTerm cData35516 cData4 :=
  (.mul cData35533 cData35528)

def cData35554 : TypedTerm cData35516 cData4 :=
  (.neg cData35553)

def cData35555 : TypedTerm cData35516 cData4 :=
  (.add cData35552 cData35554)

def cData35556 : TypedTerm cData35516 cData4 :=
  (.mul cData35555 cData35543)

def cData35557 : TypedTerm cData35516 cData4 :=
  (.add cData35539 cData35540)

def cData35558 : TypedTerm cData35516 cData4 :=
  (.mul cData35557 cData35549)

def cData35559 : TypedTerm cData35516 cData4 :=
  (.add cData35556 cData35558)

def cData35560 : TypedTerm cData35516 cData5 :=
  (.pair cData35551 cData35559)

def cData35561 : TypedTerm cData35516 cData15 :=
  (.pair cData35518 cData35560)

def cData35562 : TypedTerm cData13741 cData16 :=
  (.map cData35515 cData35561)

def cData35563 : Σ a, TypedTerm cData13741 a :=
  ⟨(.list (.prod .scalar (.prod .scalar .scalar))), cData35562⟩

def cProof438 : P :=
  (.exIntro cData10714 cProof437)

theorem cAccepted438 : checkTyped inferRule cData13741 cData27436 cData27631 cProof438 = true :=
  (NativeJointStructuralComposition.exIntro inferRule cData13741 cData27436 (.list (.prod .scalar (.prod .scalar .scalar))) cData27630 cData10714 cData35563 cData35562 cProof437 (by rfl) (by rfl) cAccepted437)

def cProof439 : P :=
  (.exElim (.list (.prod .scalar (.prod .scalar .scalar))) cData10764 cProof371 cProof438)

theorem cAccepted439 : checkTyped inferRule cData13740 cData27054 cData26177 cProof439 = true :=
  (NativeJointStructuralComposition.exElim inferRule cData13740 cData27054 (.list (.prod .scalar (.prod .scalar .scalar))) cData10764 cData25981 cData26177 cProof371 cProof438 (by rfl) cAccepted371 cAccepted438)

def cProof440 : P :=
  (.allIntro cProof439)

theorem cAccepted440 : checkTyped inferRule cData12786 cData26650 cData26178 cProof440 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData12786 cData26650 .index cData26177 cProof439 cAccepted439)

def cProof441 : P :=
  (.hyp 1)

theorem cAccepted441 : checkTyped inferRule cData12786 cData26650 cData26007 cProof441 = true :=
  by decide +kernel

def cData35564 : TypedTerm cData13644 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData35565 : TypedTerm cData13644 cData7 :=
  (.fst cData35564)

def cData35566 : TypedTerm cData13644 cData11 :=
  (.snd cData35564)

def cData35567 : TypedTerm cData13644 cData10 :=
  (.snd cData35566)

def cData35568 : TypedTerm cData13644 cData5 :=
  (.fst cData35567)

def cData35569 : TypedTerm cData13644 cData4 :=
  (.fst cData35568)

def cData35570 : TypedTerm cData13644 cData4 :=
  (.mul cData35569 cData13653)

def cData35571 : TypedTerm cData13644 cData4 :=
  (.star cData35569)

def cData35572 : TypedTerm cData13644 cData4 :=
  (.mul cData13652 cData35571)

def cData35573 : TypedTerm cData13644 cData4 :=
  (.neg cData35572)

def cData35574 : TypedTerm cData13644 cData4 :=
  (.add cData35570 cData35573)

def cData35575 : TypedTerm cData13644 cData4 :=
  (.snd cData35568)

def cData35576 : TypedTerm cData13644 cData4 :=
  (.mul cData35575 cData13661)

def cData35577 : TypedTerm cData13644 cData4 :=
  (.star cData35575)

def cData35578 : TypedTerm cData13644 cData4 :=
  (.mul cData13660 cData35577)

def cData35579 : TypedTerm cData13644 cData4 :=
  (.neg cData35578)

def cData35580 : TypedTerm cData13644 cData4 :=
  (.add cData35576 cData35579)

def cData35581 : TypedTerm cData13644 cData4 :=
  (.add cData35574 cData35580)

def cData35582 : TypedTerm cData13644 cData4 :=
  (.add cData35574 cData35581)

def cData35583 : TypedTerm cData13644 cData4 :=
  (.mul cData35582 cData13670)

def cData35584 : TypedTerm cData13644 cData4 :=
  (.mul cData35569 cData13661)

def cData35585 : TypedTerm cData13644 cData4 :=
  (.mul cData13652 cData35577)

def cData35586 : TypedTerm cData13644 cData4 :=
  (.neg cData35585)

def cData35587 : TypedTerm cData13644 cData4 :=
  (.add cData35584 cData35586)

def cData35588 : TypedTerm cData13644 cData4 :=
  (.mul cData35587 cData13676)

def cData35589 : TypedTerm cData13644 cData4 :=
  (.add cData35583 cData35588)

def cData35590 : TypedTerm cData13644 cData4 :=
  (.mul cData35575 cData13653)

def cData35591 : TypedTerm cData13644 cData4 :=
  (.mul cData13660 cData35571)

def cData35592 : TypedTerm cData13644 cData4 :=
  (.neg cData35591)

def cData35593 : TypedTerm cData13644 cData4 :=
  (.add cData35590 cData35592)

def cData35594 : TypedTerm cData13644 cData4 :=
  (.mul cData35593 cData13670)

def cData35595 : TypedTerm cData13644 cData4 :=
  (.add cData35580 cData35581)

def cData35596 : TypedTerm cData13644 cData4 :=
  (.mul cData35595 cData13676)

def cData35597 : TypedTerm cData13644 cData4 :=
  (.add cData35594 cData35596)

def cData35598 : TypedTerm cData13644 cData5 :=
  (.pair cData35589 cData35597)

def cData35599 : TypedTerm cData13644 cData6 :=
  (.app cData35565 cData35598)

def cData35600 : TypedTerm cData13644 cData4 :=
  (.mul cData35582 cData13690)

def cData35601 : TypedTerm cData13644 cData4 :=
  (.mul cData35587 cData13692)

def cData35602 : TypedTerm cData13644 cData4 :=
  (.add cData35600 cData35601)

def cData35603 : TypedTerm cData13644 cData4 :=
  (.mul cData35593 cData13690)

def cData35604 : TypedTerm cData13644 cData4 :=
  (.mul cData35595 cData13692)

def cData35605 : TypedTerm cData13644 cData4 :=
  (.add cData35603 cData35604)

def cData35606 : TypedTerm cData13644 cData5 :=
  (.pair cData35602 cData35605)

def cData35607 : TypedTerm cData13644 cData4 :=
  (.app cData35599 cData35606)

def cData35608 : TypedTerm cData13575 cData6 :=
  (.lam cData35607)

def cData35609 : TypedTerm cData12786 cData7 :=
  (.lam cData35608)

def cData35610 : TypedTerm cData12786 cData4 :=
  (.mul cData25998 cData13711)

def cData35611 : TypedTerm cData12786 cData4 :=
  (.mul cData13626 cData25999)

def cData35612 : TypedTerm cData12786 cData4 :=
  (.neg cData35611)

def cData35613 : TypedTerm cData12786 cData4 :=
  (.add cData35610 cData35612)

def cData35614 : TypedTerm cData12786 cData4 :=
  (.mul cData26001 cData13716)

def cData35615 : TypedTerm cData12786 cData4 :=
  (.mul cData13630 cData26002)

def cData35616 : TypedTerm cData12786 cData4 :=
  (.neg cData35615)

def cData35617 : TypedTerm cData12786 cData4 :=
  (.add cData35614 cData35616)

def cData35618 : TypedTerm cData12786 cData4 :=
  (.add cData35613 cData35617)

def cData35619 : TypedTerm cData12786 cData4 :=
  (.add cData35613 cData35618)

def cData35620 : TypedTerm cData12786 cData4 :=
  (.mul cData35619 cData25998)

def cData35621 : TypedTerm cData12786 cData4 :=
  (.mul cData25998 cData13716)

def cData35622 : TypedTerm cData12786 cData4 :=
  (.mul cData13626 cData26002)

def cData35623 : TypedTerm cData12786 cData4 :=
  (.neg cData35622)

def cData35624 : TypedTerm cData12786 cData4 :=
  (.add cData35621 cData35623)

def cData35625 : TypedTerm cData12786 cData4 :=
  (.mul cData35624 cData26001)

def cData35626 : TypedTerm cData12786 cData4 :=
  (.add cData35620 cData35625)

def cData35627 : TypedTerm cData12786 cData4 :=
  (.mul cData26001 cData13711)

def cData35628 : TypedTerm cData12786 cData4 :=
  (.mul cData13630 cData25999)

def cData35629 : TypedTerm cData12786 cData4 :=
  (.neg cData35628)

def cData35630 : TypedTerm cData12786 cData4 :=
  (.add cData35627 cData35629)

def cData35631 : TypedTerm cData12786 cData4 :=
  (.mul cData35630 cData25998)

def cData35632 : TypedTerm cData12786 cData4 :=
  (.add cData35617 cData35618)

def cData35633 : TypedTerm cData12786 cData4 :=
  (.mul cData35632 cData26001)

def cData35634 : TypedTerm cData12786 cData4 :=
  (.add cData35631 cData35633)

def cData35635 : TypedTerm cData12786 cData5 :=
  (.pair cData35626 cData35634)

def cData35636 : TypedTerm cData26675 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData35637 : TypedTerm cData26675 cData11 :=
  (.snd cData35636)

def cData35638 : TypedTerm cData26675 cData10 :=
  (.snd cData35637)

def cData35639 : TypedTerm cData26675 cData9 :=
  (.snd cData35638)

def cData35640 : TypedTerm cData26675 cData8 :=
  (.bound (.succ .zero))

def cData35641 : TypedTerm cData26675 cData6 :=
  (.app cData35639 cData35640)

def cData35642 : TypedTerm cData26675 cData5 :=
  (.fst cData35638)

def cData35643 : TypedTerm cData26675 cData4 :=
  (.fst cData35642)

def cData35644 : TypedTerm cData26675 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData35645 : TypedTerm cData26675 cData4 :=
  (.fst cData35644)

def cData35646 : TypedTerm cData26675 cData4 :=
  (.star cData35645)

def cData35647 : TypedTerm cData26675 cData4 :=
  (.mul cData35643 cData35646)

def cData35648 : TypedTerm cData26675 cData4 :=
  (.star cData35643)

def cData35649 : TypedTerm cData26675 cData4 :=
  (.mul cData35645 cData35648)

def cData35650 : TypedTerm cData26675 cData4 :=
  (.neg cData35649)

def cData35651 : TypedTerm cData26675 cData4 :=
  (.add cData35647 cData35650)

def cData35652 : TypedTerm cData26675 cData4 :=
  (.snd cData35642)

def cData35653 : TypedTerm cData26675 cData4 :=
  (.snd cData35644)

def cData35654 : TypedTerm cData26675 cData4 :=
  (.star cData35653)

def cData35655 : TypedTerm cData26675 cData4 :=
  (.mul cData35652 cData35654)

def cData35656 : TypedTerm cData26675 cData4 :=
  (.star cData35652)

def cData35657 : TypedTerm cData26675 cData4 :=
  (.mul cData35653 cData35656)

def cData35658 : TypedTerm cData26675 cData4 :=
  (.neg cData35657)

def cData35659 : TypedTerm cData26675 cData4 :=
  (.add cData35655 cData35658)

def cData35660 : TypedTerm cData26675 cData4 :=
  (.add cData35651 cData35659)

def cData35661 : TypedTerm cData26675 cData4 :=
  (.add cData35651 cData35660)

def cData35662 : TypedTerm cData26675 cData4 :=
  (.star cData35661)

def cData35663 : TypedTerm cData26675 cData4 :=
  (.mul cData35662 cData26798)

def cData35664 : TypedTerm cData26675 cData4 :=
  (.mul cData35652 cData35646)

def cData35665 : TypedTerm cData26675 cData4 :=
  (.mul cData35653 cData35648)

def cData35666 : TypedTerm cData26675 cData4 :=
  (.neg cData35665)

def cData35667 : TypedTerm cData26675 cData4 :=
  (.add cData35664 cData35666)

def cData35668 : TypedTerm cData26675 cData4 :=
  (.star cData35667)

def cData35669 : TypedTerm cData26675 cData4 :=
  (.mul cData35668 cData26802)

def cData35670 : TypedTerm cData26675 cData4 :=
  (.add cData35663 cData35669)

def cData35671 : TypedTerm cData26675 cData4 :=
  (.mul cData35643 cData35654)

def cData35672 : TypedTerm cData26675 cData4 :=
  (.mul cData35645 cData35656)

def cData35673 : TypedTerm cData26675 cData4 :=
  (.neg cData35672)

def cData35674 : TypedTerm cData26675 cData4 :=
  (.add cData35671 cData35673)

def cData35675 : TypedTerm cData26675 cData4 :=
  (.star cData35674)

def cData35676 : TypedTerm cData26675 cData4 :=
  (.mul cData35675 cData26798)

def cData35677 : TypedTerm cData26675 cData4 :=
  (.add cData35659 cData35660)

def cData35678 : TypedTerm cData26675 cData4 :=
  (.star cData35677)

def cData35679 : TypedTerm cData26675 cData4 :=
  (.mul cData35678 cData26802)

def cData35680 : TypedTerm cData26675 cData4 :=
  (.add cData35676 cData35679)

def cData35681 : TypedTerm cData26675 cData5 :=
  (.pair cData35670 cData35680)

def cData35682 : TypedTerm cData26675 cData4 :=
  (.app cData35641 cData35681)

def cData35683 : TypedTerm cData13740 cData6 :=
  (.lam cData35682)

def cData35684 : TypedTerm cData12786 cData9 :=
  (.lam cData35683)

def cData35685 : TypedTerm cData12786 cData10 :=
  (.pair cData35635 cData35684)

def cData35686 : TypedTerm cData12786 cData11 :=
  (.pair cData25992 cData35685)

def cData35687 : TypedTerm cData12786 cData12 :=
  (.pair cData35609 cData35686)

def cData35688 : TypedTerm cData12786 cData105 :=
  (.pair cData35609 cData35687)

def cData35689 : TypedTerm cData12786 cData7 :=
  (.fst cData35688)

def cData35690 : TypedFormula cData12786 :=
  (.eq cData35689 cData35609)

def cData35691 : TypedTerm cData12786 cData12 :=
  (.snd cData35688)

def cData35692 : TypedTerm cData12786 cData7 :=
  (.fst cData35691)

def cData35693 : TypedFormula cData12786 :=
  (.eq cData35692 cData35689)

def cData35694 : TypedTerm cData12786 cData11 :=
  (.snd cData35691)

def cData35695 : TypedTerm cData12786 cData4 :=
  (.fst cData35694)

def cData35696 : TypedFormula cData12786 :=
  (.eq cData35695 cData25992)

def cData35697 : TypedTerm cData12786 cData10 :=
  (.snd cData35694)

def cData35698 : TypedTerm cData12786 cData5 :=
  (.fst cData35697)

def cData35699 : TypedFormula cData12786 :=
  (.eq cData35698 cData35635)

def cData35700 : TypedTerm cData13750 cData4 :=
  (.fst cData27665)

def cData35701 : TypedTerm cData13750 cData4 :=
  (.star cData35700)

def cData35702 : TypedTerm cData13750 cData4 :=
  (.mul cData13756 cData35701)

def cData35703 : TypedTerm cData13750 cData4 :=
  (.snd cData27665)

def cData35704 : TypedTerm cData13750 cData4 :=
  (.star cData35703)

def cData35705 : TypedTerm cData13750 cData4 :=
  (.mul cData13761 cData35704)

def cData35706 : TypedTerm cData13750 cData4 :=
  (.add cData35702 cData35705)

def cData35707 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData35706)

def cData35708 : TypedTerm cData13750 cData4 :=
  (.mul cData35707 cData35707)

def cData35709 : TypedTerm cData13750 cData4 :=
  (.mul cData35708 cData35707)

def cData35710 : TypedTerm cData13750 cData4 :=
  (.neg cData35706)

def cData35711 : TypedTerm cData13750 cData4 :=
  (.add cData13754 cData35710)

def cData35712 : TypedTerm cData13750 cData4 :=
  (.mul cData35711 cData35711)

def cData35713 : TypedTerm cData13750 cData4 :=
  (.mul cData35712 cData35711)

def cData35714 : TypedTerm cData13750 cData4 :=
  (.inv cData35713)

def cData35715 : TypedTerm cData13750 cData4 :=
  (.ite cData25976 cData35709 cData35714)

def cData35716 : TypedTerm cData13750 cData4 :=
  (.mul cData13752 cData35715)

def cData35717 : TypedTerm cData13748 cData4 :=
  (.sum cData13749 cData35716)

def cData35718 : TypedTerm cData13741 cData6 :=
  (.lam cData35717)

def cData35719 : TypedFormula cData13741 :=
  (.eq cData26175 cData35718)

def cData35720 : TypedFormula cData13741 :=
  (.imp cData25981 cData35719)

def cData35721 : TypedFormula cData13740 :=
  (.all cData16 cData35720)

def cData35722 : TypedFormula cData12786 :=
  (.all cData8 cData35721)

def cData35723 : TypedFormula cData12786 :=
  (.conj cData35699 cData35722)

def cData35724 : TypedFormula cData12786 :=
  (.conj cData35696 cData35723)

def cData35725 : TypedFormula cData12786 :=
  (.conj cData35693 cData35724)

def cData35726 : TypedFormula cData12786 :=
  (.conj cData35690 cData35725)

def cData35727 : TypedFormula cData12786 :=
  (.conj cData26017 cData35726)

def cProof442 : P :=
  (.hyp 0)

theorem cAccepted442 : checkTyped inferRule cData12786 cData26650 cData26017 cProof442 = true :=
  by decide +kernel

def cData35728 : TypedFormula cData12786 :=
  (.eq cData35609 cData35609)

def cData35729 : TypedFormula cData12786 :=
  (.imp cData35728 cData35690)

def cProof443 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.fst (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 1))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.snd (.fst (.snd (.snd (.bound 1))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.fst (.fst (.snd (.snd (.bound 1)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 1))))) (.star (.fst (.bound 0)))) (.neg (.mul (.fst (.bound 0)) (.star (.fst (.fst (.snd (.snd (.bound 1))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 1))))) (.star (.snd (.bound 0)))) (.neg (.mul (.snd (.bound 0)) (.star (.snd (.fst (.snd (.snd (.bound 1))))))))))) (.snd (.fst (.snd (.snd (.bound 1)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 3)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3)))))))))))) (.snd (.bound 0))))))))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0))))))))))))))

theorem cAccepted443 : checkTyped inferRule cData12786 cData26650 cData35729 cProof443 = true :=
  by decide +kernel

def cData35730 : TypedFormula cData12786 :=
  (.imp cData35728 cData35728)

def cProof444 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0)))))))) (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 3)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.bound 0))))))))))))))

theorem cAccepted444 : checkTyped inferRule cData12786 cData26650 cData35730 cProof444 = true :=
  by decide +kernel

def cProof445 : P :=
  .eqRefl

theorem cAccepted445 : checkTyped inferRule cData12786 cData26650 cData35728 cProof445 = true :=
  by decide +kernel

def cProof446 : P :=
  (.impElim cData10939 cProof444 cProof445)

theorem cAccepted446 : checkTyped inferRule cData12786 cData26650 cData35728 cProof446 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData12786 cData26650 cData35728 cData35728 cData10939 cProof444 cProof445 (by rfl) cAccepted444 cAccepted445)

def cProof447 : P :=
  (.impElim cData10939 cProof443 cProof446)

theorem cAccepted447 : checkTyped inferRule cData12786 cData26650 cData35690 cProof447 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData12786 cData26650 cData35690 cData35728 cData10939 cProof443 cProof446 (by rfl) cAccepted443 cAccepted446)
end Concise.NativeJointCompositionalCertificate
