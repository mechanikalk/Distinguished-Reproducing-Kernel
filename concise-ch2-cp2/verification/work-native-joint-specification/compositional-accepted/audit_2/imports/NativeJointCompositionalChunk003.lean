import NativeJointCompositionalChunk002

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)

def cData5534 : TypedTerm cData4244 cData4 :=
  (.mul cData4410 cData4407)

def cData5535 : TypedTerm cData4244 cData4 :=
  (.mul cData4418 cData4415)

def cData5536 : TypedTerm cData4244 cData4 :=
  (.add cData5534 cData5535)

def cData5537 : TypedTerm cData4244 cData4 :=
  .zero

def cData5538 : TypedFormula cData4244 :=
  (.eq cData5536 cData5537)

def cData5539 : TypedTerm cData4244 cData4 :=
  (.mul cData4405 cData4415)

def cData5540 : TypedTerm cData4244 cData4 :=
  (.mul cData4414 cData4407)

def cData5541 : TypedTerm cData4244 cData4 :=
  (.neg cData5540)

def cData5542 : TypedTerm cData4244 cData4 :=
  (.add cData5539 cData5541)

def cData5543 : TypedFormula cData4244 :=
  (.eq cData5542 cData4403)

def cData5544 : TypedFormula cData4244 :=
  (.conj cData5538 cData5543)

def cData5545 : TypedTerm cData4244 cData7 :=
  (.fst cData4245)

def cData5546 : TypedTerm cData4345 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData5547 : TypedTerm cData4345 cData4 :=
  .one

def cData5548 : TypedTerm cData4345 cData4 :=
  (.star cData4391)

def cData5549 : TypedTerm cData4345 cData4 :=
  (.mul cData4371 cData5548)

def cData5550 : TypedTerm cData4345 cData4 :=
  (.star cData4393)

def cData5551 : TypedTerm cData4345 cData4 :=
  (.mul cData4377 cData5550)

def cData5552 : TypedTerm cData4345 cData4 :=
  (.add cData5549 cData5551)

def cData5553 : TypedTerm cData4345 cData4 :=
  (.add cData5547 cData5552)

def cData5554 : TypedTerm cData4345 cData4 :=
  (.mul cData5553 cData5553)

def cData5555 : TypedTerm cData4345 cData4 :=
  (.mul cData5554 cData5553)

def cData5556 : TypedTerm cData4345 cData4 :=
  (.neg cData5552)

def cData5557 : TypedTerm cData4345 cData4 :=
  (.add cData5547 cData5556)

def cData5558 : TypedTerm cData4345 cData4 :=
  (.mul cData5557 cData5557)

def cData5559 : TypedTerm cData4345 cData4 :=
  (.mul cData5558 cData5557)

def cData5560 : TypedTerm cData4345 cData4 :=
  (.inv cData5559)

def cData5561 : TypedTerm cData4345 cData4 :=
  (.ite cData5546 cData5555 cData5560)

def cData5562 : TypedTerm cData4251 cData6 :=
  (.lam cData5561)

def cData5563 : TypedTerm cData4244 cData7 :=
  (.lam cData5562)

def cData5564 : TypedFormula cData4244 :=
  (.eq cData5545 cData5563)

def cData5565 : TypedTerm cData4244 cData4 :=
  (.star cData4403)

def cData5566 : TypedTerm cData4244 cData4 :=
  (.mul cData5565 cData4403)

def cData5567 : TypedTerm cData4244 cData4 :=
  .one

def cData5568 : TypedFormula cData4244 :=
  (.eq cData5566 cData5567)

def cData5569 : TypedTerm cData4244 cData4 :=
  (.mul cData4410 cData4405)

def cData5570 : TypedTerm cData4244 cData4 :=
  (.mul cData4418 cData4414)

def cData5571 : TypedTerm cData4244 cData4 :=
  (.add cData5569 cData5570)

def cData5572 : TypedFormula cData4244 :=
  (.eq cData5571 cData5567)

def cData5573 : TypedFormula cData4244 :=
  (.conj cData5568 cData5572)

def cData5574 : TypedFormula cData4244 :=
  (.conj cData5564 cData5573)

def cData5575 : List Ty :=
  [cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5576 : TypedTerm cData5575 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData5577 : TypedTerm cData5575 cData11 :=
  (.snd cData5576)

def cData5578 : TypedTerm cData5575 cData10 :=
  (.snd cData5577)

def cData5579 : TypedTerm cData5575 cData9 :=
  (.snd cData5578)

def cData5580 : TypedTerm cData5575 cData8 :=
  (.bound (.succ .zero))

def cData5581 : TypedTerm cData5575 cData6 :=
  (.app cData5579 cData5580)

def cData5582 : List Ty :=
  [cData5, cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5583 : TypedTerm cData5582 cData16 :=
  (.bound (.succ .zero))

def cData5584 : List Ty :=
  [cData15, cData5, cData16, cData8, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5585 : TypedTerm cData5584 cData15 :=
  (.bound .zero)

def cData5586 : TypedTerm cData5584 cData4 :=
  (.fst cData5585)

def cData5587 : TypedTerm cData5584 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData5588 : TypedTerm cData5584 cData4 :=
  .one

def cData5589 : TypedTerm cData5584 cData5 :=
  (.bound (.succ .zero))

def cData5590 : TypedTerm cData5584 cData4 :=
  (.fst cData5589)

def cData5591 : TypedTerm cData5584 cData5 :=
  (.snd cData5585)

def cData5592 : TypedTerm cData5584 cData4 :=
  (.fst cData5591)

def cData5593 : TypedTerm cData5584 cData4 :=
  (.star cData5592)

def cData5594 : TypedTerm cData5584 cData4 :=
  (.mul cData5590 cData5593)

def cData5595 : TypedTerm cData5584 cData4 :=
  (.snd cData5589)

def cData5596 : TypedTerm cData5584 cData4 :=
  (.snd cData5591)

def cData5597 : TypedTerm cData5584 cData4 :=
  (.star cData5596)

def cData5598 : TypedTerm cData5584 cData4 :=
  (.mul cData5595 cData5597)

def cData5599 : TypedTerm cData5584 cData4 :=
  (.add cData5594 cData5598)

def cData5600 : TypedTerm cData5584 cData4 :=
  (.add cData5588 cData5599)

def cData5601 : TypedTerm cData5584 cData4 :=
  (.mul cData5600 cData5600)

def cData5602 : TypedTerm cData5584 cData4 :=
  (.mul cData5601 cData5600)

def cData5603 : TypedTerm cData5584 cData4 :=
  (.neg cData5599)

def cData5604 : TypedTerm cData5584 cData4 :=
  (.add cData5588 cData5603)

def cData5605 : TypedTerm cData5584 cData4 :=
  (.mul cData5604 cData5604)

def cData5606 : TypedTerm cData5584 cData4 :=
  (.mul cData5605 cData5604)

def cData5607 : TypedTerm cData5584 cData4 :=
  (.inv cData5606)

def cData5608 : TypedTerm cData5584 cData4 :=
  (.ite cData5587 cData5602 cData5607)

def cData5609 : TypedTerm cData5584 cData4 :=
  (.mul cData5586 cData5608)

def cData5610 : TypedTerm cData5582 cData4 :=
  (.sum cData5583 cData5609)

def cData5611 : TypedTerm cData5575 cData6 :=
  (.lam cData5610)

def cData5612 : TypedFormula cData5575 :=
  (.eq cData5581 cData5611)

def cData5613 : TypedFormula cData4440 :=
  (.ex cData16 cData5612)

def cData5614 : TypedFormula cData4244 :=
  (.all cData8 cData5613)

def cData5615 : TypedTerm cData4244 cData5 :=
  (.fst cData5317)

def cData5616 : TypedTerm cData4244 cData4 :=
  (.fst cData5615)

def cData5617 : TypedTerm cData4244 cData4 :=
  (.star cData5616)

def cData5618 : TypedTerm cData4244 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData5619 : TypedTerm cData4244 cData4 :=
  (.fst cData5618)

def cData5620 : TypedTerm cData4244 cData4 :=
  (.mul cData5617 cData5619)

def cData5621 : TypedTerm cData4244 cData4 :=
  (.snd cData5615)

def cData5622 : TypedTerm cData4244 cData4 :=
  (.star cData5621)

def cData5623 : TypedTerm cData4244 cData4 :=
  (.snd cData5618)

def cData5624 : TypedTerm cData4244 cData4 :=
  (.mul cData5622 cData5623)

def cData5625 : TypedTerm cData4244 cData4 :=
  (.add cData5620 cData5624)

def cData5626 : TypedFormula cData4244 :=
  (.eq cData5625 cData5537)

def cData5627 : TypedTerm cData4244 cData4 :=
  (.mul cData5616 cData5623)

def cData5628 : TypedTerm cData4244 cData4 :=
  (.mul cData5621 cData5619)

def cData5629 : TypedTerm cData4244 cData4 :=
  (.neg cData5628)

def cData5630 : TypedTerm cData4244 cData4 :=
  (.add cData5627 cData5629)

def cData5631 : TypedTerm cData4244 cData4 :=
  (.fst cData5316)

def cData5632 : TypedFormula cData4244 :=
  (.eq cData5630 cData5631)

def cData5633 : TypedFormula cData4244 :=
  (.conj cData5626 cData5632)

def cData5634 : TypedTerm cData4251 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData5635 : TypedTerm cData4251 cData11 :=
  (.snd cData5634)

def cData5636 : TypedTerm cData4251 cData10 :=
  (.snd cData5635)

def cData5637 : TypedTerm cData4251 cData5 :=
  (.fst cData5636)

def cData5638 : TypedTerm cData4251 cData4 :=
  (.fst cData5637)

def cData5639 : TypedTerm cData4251 cData4 :=
  (.star cData5638)

def cData5640 : TypedTerm cData4251 cData5 :=
  (.bound .zero)

def cData5641 : TypedTerm cData4251 cData4 :=
  (.fst cData5640)

def cData5642 : TypedTerm cData4251 cData4 :=
  (.mul cData5639 cData5641)

def cData5643 : TypedTerm cData4251 cData4 :=
  (.snd cData5637)

def cData5644 : TypedTerm cData4251 cData4 :=
  (.star cData5643)

def cData5645 : TypedTerm cData4251 cData4 :=
  (.snd cData5640)

def cData5646 : TypedTerm cData4251 cData4 :=
  (.mul cData5644 cData5645)

def cData5647 : TypedTerm cData4251 cData4 :=
  (.add cData5642 cData5646)

def cData5648 : TypedTerm cData4251 cData4 :=
  .zero

def cData5649 : TypedFormula cData4251 :=
  (.eq cData5647 cData5648)

def cData5650 : TypedTerm cData4251 cData4 :=
  (.mul cData5638 cData5645)

def cData5651 : TypedTerm cData4251 cData4 :=
  (.mul cData5643 cData5641)

def cData5652 : TypedTerm cData4251 cData4 :=
  (.neg cData5651)

def cData5653 : TypedTerm cData4251 cData4 :=
  (.add cData5650 cData5652)

def cData5654 : TypedTerm cData4251 cData4 :=
  (.fst cData5635)

def cData5655 : TypedFormula cData4251 :=
  (.eq cData5653 cData5654)

def cData5656 : TypedFormula cData4251 :=
  (.conj cData5649 cData5655)

def cData5657 : TypedTerm cData4251 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData5658 : TypedFormula cData4251 :=
  (.eq cData5640 cData5657)

def cData5659 : TypedFormula cData4251 :=
  (.imp cData5656 cData5658)

def cData5660 : TypedFormula cData4244 :=
  (.all cData5 cData5659)

def cData5661 : TypedFormula cData4244 :=
  (.conj cData5633 cData5660)

def cData5662 : TypedTerm cData5575 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData5663 : TypedTerm cData5575 cData11 :=
  (.snd cData5662)

def cData5664 : TypedTerm cData5575 cData10 :=
  (.snd cData5663)

def cData5665 : TypedTerm cData5575 cData9 :=
  (.snd cData5664)

def cData5666 : TypedTerm cData5575 cData6 :=
  (.app cData5665 cData5580)

def cData5667 : TypedTerm cData5584 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData5668 : TypedTerm cData5584 cData4 :=
  (.ite cData5667 cData5602 cData5607)

def cData5669 : TypedTerm cData5584 cData4 :=
  (.mul cData5586 cData5668)

def cData5670 : TypedTerm cData5582 cData4 :=
  (.sum cData5583 cData5669)

def cData5671 : TypedTerm cData5575 cData6 :=
  (.lam cData5670)

def cData5672 : TypedFormula cData5575 :=
  (.eq cData5666 cData5671)

def cData5673 : TypedFormula cData4440 :=
  (.ex cData16 cData5672)

def cData5674 : TypedFormula cData4244 :=
  (.all cData8 cData5673)

def cData5675 : TypedTerm cData4244 cData7 :=
  (.fst cData5315)

def cData5676 : TypedTerm cData4345 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData5677 : TypedTerm cData4345 cData4 :=
  (.ite cData5676 cData5555 cData5560)

def cData5678 : TypedTerm cData4251 cData6 :=
  (.lam cData5677)

def cData5679 : TypedTerm cData4244 cData7 :=
  (.lam cData5678)

def cData5680 : TypedFormula cData4244 :=
  (.eq cData5675 cData5679)

def cData5681 : TypedTerm cData4244 cData4 :=
  (.star cData5631)

def cData5682 : TypedTerm cData4244 cData4 :=
  (.mul cData5681 cData5631)

def cData5683 : TypedFormula cData4244 :=
  (.eq cData5682 cData5567)

def cData5684 : TypedTerm cData4244 cData4 :=
  (.mul cData5617 cData5616)

def cData5685 : TypedTerm cData4244 cData4 :=
  (.mul cData5622 cData5621)

def cData5686 : TypedTerm cData4244 cData4 :=
  (.add cData5684 cData5685)

def cData5687 : TypedFormula cData4244 :=
  (.eq cData5686 cData5567)

def cData5688 : TypedFormula cData4244 :=
  (.conj cData5683 cData5687)

def cData5689 : TypedFormula cData4244 :=
  (.conj cData5680 cData5688)

def cData5690 : TypedFormula cData4244 :=
  (.conj cData5674 cData5689)

def cData5691 : List (TypedFormula cData4244) :=
  [cData4281, cData5544, cData5574, cData5614, cData5661, cData5690]

def cData5692 : List Ty :=
  [cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5693 : List Ty :=
  [cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5694 : List Ty :=
  [cData5, cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5695 : TypedTerm cData5694 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData5696 : TypedTerm cData5694 cData7 :=
  (.fst cData5695)

def cData5697 : TypedTerm cData5694 cData11 :=
  (.snd cData5695)

def cData5698 : TypedTerm cData5694 cData10 :=
  (.snd cData5697)

def cData5699 : TypedTerm cData5694 cData5 :=
  (.fst cData5698)

def cData5700 : TypedTerm cData5694 cData4 :=
  (.fst cData5699)

def cData5701 : TypedTerm cData5694 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData5702 : TypedTerm cData5694 cData4 :=
  (.fst cData5701)

def cData5703 : TypedTerm cData5694 cData4 :=
  (.star cData5702)

def cData5704 : TypedTerm cData5694 cData4 :=
  (.mul cData5700 cData5703)

def cData5705 : TypedTerm cData5694 cData4 :=
  (.star cData5700)

def cData5706 : TypedTerm cData5694 cData4 :=
  (.mul cData5702 cData5705)

def cData5707 : TypedTerm cData5694 cData4 :=
  (.neg cData5706)

def cData5708 : TypedTerm cData5694 cData4 :=
  (.add cData5704 cData5707)

def cData5709 : TypedTerm cData5694 cData4 :=
  (.snd cData5699)

def cData5710 : TypedTerm cData5694 cData4 :=
  (.snd cData5701)

def cData5711 : TypedTerm cData5694 cData4 :=
  (.star cData5710)

def cData5712 : TypedTerm cData5694 cData4 :=
  (.mul cData5709 cData5711)

def cData5713 : TypedTerm cData5694 cData4 :=
  (.star cData5709)

def cData5714 : TypedTerm cData5694 cData4 :=
  (.mul cData5710 cData5713)

def cData5715 : TypedTerm cData5694 cData4 :=
  (.neg cData5714)

def cData5716 : TypedTerm cData5694 cData4 :=
  (.add cData5712 cData5715)

def cData5717 : TypedTerm cData5694 cData4 :=
  (.add cData5708 cData5716)

def cData5718 : TypedTerm cData5694 cData4 :=
  (.add cData5708 cData5717)

def cData5719 : TypedTerm cData5694 cData5 :=
  (.bound (.succ .zero))

def cData5720 : TypedTerm cData5694 cData4 :=
  (.fst cData5719)

def cData5721 : TypedTerm cData5694 cData4 :=
  (.mul cData5718 cData5720)

def cData5722 : TypedTerm cData5694 cData4 :=
  (.mul cData5700 cData5711)

def cData5723 : TypedTerm cData5694 cData4 :=
  (.mul cData5702 cData5713)

def cData5724 : TypedTerm cData5694 cData4 :=
  (.neg cData5723)

def cData5725 : TypedTerm cData5694 cData4 :=
  (.add cData5722 cData5724)

def cData5726 : TypedTerm cData5694 cData4 :=
  (.snd cData5719)

def cData5727 : TypedTerm cData5694 cData4 :=
  (.mul cData5725 cData5726)

def cData5728 : TypedTerm cData5694 cData4 :=
  (.add cData5721 cData5727)

def cData5729 : TypedTerm cData5694 cData4 :=
  (.mul cData5709 cData5703)

def cData5730 : TypedTerm cData5694 cData4 :=
  (.mul cData5710 cData5705)

def cData5731 : TypedTerm cData5694 cData4 :=
  (.neg cData5730)

def cData5732 : TypedTerm cData5694 cData4 :=
  (.add cData5729 cData5731)

def cData5733 : TypedTerm cData5694 cData4 :=
  (.mul cData5732 cData5720)

def cData5734 : TypedTerm cData5694 cData4 :=
  (.add cData5716 cData5717)

def cData5735 : TypedTerm cData5694 cData4 :=
  (.mul cData5734 cData5726)

def cData5736 : TypedTerm cData5694 cData4 :=
  (.add cData5733 cData5735)

def cData5737 : TypedTerm cData5694 cData5 :=
  (.pair cData5728 cData5736)

def cData5738 : TypedTerm cData5694 cData6 :=
  (.app cData5696 cData5737)

def cData5739 : TypedTerm cData5694 cData5 :=
  (.bound .zero)

def cData5740 : TypedTerm cData5694 cData4 :=
  (.fst cData5739)

def cData5741 : TypedTerm cData5694 cData4 :=
  (.mul cData5718 cData5740)

def cData5742 : TypedTerm cData5694 cData4 :=
  (.snd cData5739)

def cData5743 : TypedTerm cData5694 cData4 :=
  (.mul cData5725 cData5742)

def cData5744 : TypedTerm cData5694 cData4 :=
  (.add cData5741 cData5743)

def cData5745 : TypedTerm cData5694 cData4 :=
  (.mul cData5732 cData5740)

def cData5746 : TypedTerm cData5694 cData4 :=
  (.mul cData5734 cData5742)

def cData5747 : TypedTerm cData5694 cData4 :=
  (.add cData5745 cData5746)

def cData5748 : TypedTerm cData5694 cData5 :=
  (.pair cData5744 cData5747)

def cData5749 : TypedTerm cData5694 cData4 :=
  (.app cData5738 cData5748)

def cData5750 : TypedTerm cData5693 cData6 :=
  (.lam cData5749)

def cData5751 : TypedTerm cData5692 cData7 :=
  (.lam cData5750)

def cData5752 : TypedTerm cData5692 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData5753 : TypedTerm cData5692 cData11 :=
  (.snd cData5752)

def cData5754 : TypedTerm cData5692 cData4 :=
  (.fst cData5753)

def cData5755 : TypedTerm cData5692 cData10 :=
  (.snd cData5753)

def cData5756 : TypedTerm cData5692 cData5 :=
  (.fst cData5755)

def cData5757 : TypedTerm cData5692 cData4 :=
  (.fst cData5756)

def cData5758 : TypedTerm cData5692 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData5759 : TypedTerm cData5692 cData4 :=
  (.fst cData5758)

def cData5760 : TypedTerm cData5692 cData4 :=
  (.star cData5759)

def cData5761 : TypedTerm cData5692 cData4 :=
  (.mul cData5757 cData5760)

def cData5762 : TypedTerm cData5692 cData4 :=
  (.star cData5757)

def cData5763 : TypedTerm cData5692 cData4 :=
  (.mul cData5759 cData5762)

def cData5764 : TypedTerm cData5692 cData4 :=
  (.neg cData5763)

def cData5765 : TypedTerm cData5692 cData4 :=
  (.add cData5761 cData5764)

def cData5766 : TypedTerm cData5692 cData4 :=
  (.snd cData5756)

def cData5767 : TypedTerm cData5692 cData4 :=
  (.snd cData5758)

def cData5768 : TypedTerm cData5692 cData4 :=
  (.star cData5767)

def cData5769 : TypedTerm cData5692 cData4 :=
  (.mul cData5766 cData5768)

def cData5770 : TypedTerm cData5692 cData4 :=
  (.star cData5766)

def cData5771 : TypedTerm cData5692 cData4 :=
  (.mul cData5767 cData5770)

def cData5772 : TypedTerm cData5692 cData4 :=
  (.neg cData5771)

def cData5773 : TypedTerm cData5692 cData4 :=
  (.add cData5769 cData5772)

def cData5774 : TypedTerm cData5692 cData4 :=
  (.add cData5765 cData5773)

def cData5775 : TypedTerm cData5692 cData4 :=
  (.add cData5765 cData5774)

def cData5776 : TypedTerm cData5692 cData4 :=
  (.mul cData5775 cData5757)

def cData5777 : TypedTerm cData5692 cData4 :=
  (.mul cData5757 cData5768)

def cData5778 : TypedTerm cData5692 cData4 :=
  (.mul cData5759 cData5770)

def cData5779 : TypedTerm cData5692 cData4 :=
  (.neg cData5778)

def cData5780 : TypedTerm cData5692 cData4 :=
  (.add cData5777 cData5779)

def cData5781 : TypedTerm cData5692 cData4 :=
  (.mul cData5780 cData5766)

def cData5782 : TypedTerm cData5692 cData4 :=
  (.add cData5776 cData5781)

def cData5783 : TypedTerm cData5692 cData4 :=
  (.mul cData5766 cData5760)

def cData5784 : TypedTerm cData5692 cData4 :=
  (.mul cData5767 cData5762)

def cData5785 : TypedTerm cData5692 cData4 :=
  (.neg cData5784)

def cData5786 : TypedTerm cData5692 cData4 :=
  (.add cData5783 cData5785)

def cData5787 : TypedTerm cData5692 cData4 :=
  (.mul cData5786 cData5757)

def cData5788 : TypedTerm cData5692 cData4 :=
  (.add cData5773 cData5774)

def cData5789 : TypedTerm cData5692 cData4 :=
  (.mul cData5788 cData5766)

def cData5790 : TypedTerm cData5692 cData4 :=
  (.add cData5787 cData5789)

def cData5791 : TypedTerm cData5692 cData5 :=
  (.pair cData5782 cData5790)

def cData5792 : List Ty :=
  [cData8, cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5793 : List Ty :=
  [cData5, cData8, cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5794 : TypedTerm cData5793 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData5795 : TypedTerm cData5793 cData11 :=
  (.snd cData5794)

def cData5796 : TypedTerm cData5793 cData10 :=
  (.snd cData5795)

def cData5797 : TypedTerm cData5793 cData9 :=
  (.snd cData5796)

def cData5798 : TypedTerm cData5793 cData8 :=
  (.bound (.succ .zero))

def cData5799 : TypedTerm cData5793 cData6 :=
  (.app cData5797 cData5798)

def cData5800 : TypedTerm cData5793 cData5 :=
  (.fst cData5796)

def cData5801 : TypedTerm cData5793 cData4 :=
  (.fst cData5800)

def cData5802 : TypedTerm cData5793 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData5803 : TypedTerm cData5793 cData4 :=
  (.fst cData5802)

def cData5804 : TypedTerm cData5793 cData4 :=
  (.star cData5803)

def cData5805 : TypedTerm cData5793 cData4 :=
  (.mul cData5801 cData5804)

def cData5806 : TypedTerm cData5793 cData4 :=
  (.star cData5801)

def cData5807 : TypedTerm cData5793 cData4 :=
  (.mul cData5803 cData5806)

def cData5808 : TypedTerm cData5793 cData4 :=
  (.neg cData5807)

def cData5809 : TypedTerm cData5793 cData4 :=
  (.add cData5805 cData5808)

def cData5810 : TypedTerm cData5793 cData4 :=
  (.snd cData5800)

def cData5811 : TypedTerm cData5793 cData4 :=
  (.snd cData5802)

def cData5812 : TypedTerm cData5793 cData4 :=
  (.star cData5811)

def cData5813 : TypedTerm cData5793 cData4 :=
  (.mul cData5810 cData5812)

def cData5814 : TypedTerm cData5793 cData4 :=
  (.star cData5810)

def cData5815 : TypedTerm cData5793 cData4 :=
  (.mul cData5811 cData5814)

def cData5816 : TypedTerm cData5793 cData4 :=
  (.neg cData5815)

def cData5817 : TypedTerm cData5793 cData4 :=
  (.add cData5813 cData5816)

def cData5818 : TypedTerm cData5793 cData4 :=
  (.add cData5809 cData5817)

def cData5819 : TypedTerm cData5793 cData4 :=
  (.add cData5809 cData5818)

def cData5820 : TypedTerm cData5793 cData4 :=
  (.star cData5819)

def cData5821 : TypedTerm cData5793 cData5 :=
  (.bound .zero)

def cData5822 : TypedTerm cData5793 cData4 :=
  (.fst cData5821)

def cData5823 : TypedTerm cData5793 cData4 :=
  (.mul cData5820 cData5822)

def cData5824 : TypedTerm cData5793 cData4 :=
  (.mul cData5810 cData5804)

def cData5825 : TypedTerm cData5793 cData4 :=
  (.mul cData5811 cData5806)

def cData5826 : TypedTerm cData5793 cData4 :=
  (.neg cData5825)

def cData5827 : TypedTerm cData5793 cData4 :=
  (.add cData5824 cData5826)

def cData5828 : TypedTerm cData5793 cData4 :=
  (.star cData5827)

def cData5829 : TypedTerm cData5793 cData4 :=
  (.snd cData5821)

def cData5830 : TypedTerm cData5793 cData4 :=
  (.mul cData5828 cData5829)

def cData5831 : TypedTerm cData5793 cData4 :=
  (.add cData5823 cData5830)

def cData5832 : TypedTerm cData5793 cData4 :=
  (.mul cData5801 cData5812)

def cData5833 : TypedTerm cData5793 cData4 :=
  (.mul cData5803 cData5814)

def cData5834 : TypedTerm cData5793 cData4 :=
  (.neg cData5833)

def cData5835 : TypedTerm cData5793 cData4 :=
  (.add cData5832 cData5834)

def cData5836 : TypedTerm cData5793 cData4 :=
  (.star cData5835)

def cData5837 : TypedTerm cData5793 cData4 :=
  (.mul cData5836 cData5822)

def cData5838 : TypedTerm cData5793 cData4 :=
  (.add cData5817 cData5818)

def cData5839 : TypedTerm cData5793 cData4 :=
  (.star cData5838)

def cData5840 : TypedTerm cData5793 cData4 :=
  (.mul cData5839 cData5829)

def cData5841 : TypedTerm cData5793 cData4 :=
  (.add cData5837 cData5840)

def cData5842 : TypedTerm cData5793 cData5 :=
  (.pair cData5831 cData5841)

def cData5843 : TypedTerm cData5793 cData4 :=
  (.app cData5799 cData5842)

def cData5844 : TypedTerm cData5792 cData6 :=
  (.lam cData5843)

def cData5845 : TypedTerm cData5692 cData9 :=
  (.lam cData5844)

def cData5846 : TypedTerm cData5692 cData10 :=
  (.pair cData5791 cData5845)

def cData5847 : TypedTerm cData5692 cData11 :=
  (.pair cData5754 cData5846)

def cData5848 : TypedTerm cData5692 cData12 :=
  (.pair cData5751 cData5847)

def cData5849 : TypedTerm cData5692 cData105 :=
  (.pair cData5751 cData5848)

def cData5850 : TypedTerm cData5692 cData12 :=
  (.snd cData5849)

def cData5851 : TypedTerm cData5692 cData11 :=
  (.snd cData5850)

def cData5852 : TypedTerm cData5692 cData10 :=
  (.snd cData5851)

def cData5853 : TypedTerm cData5692 cData9 :=
  (.snd cData5852)

def cData5854 : TypedTerm cData5692 cData8 :=
  (.bound (.succ (.succ .zero)))

def cData5855 : TypedTerm cData5692 cData6 :=
  (.app cData5853 cData5854)

def cData5856 : TypedTerm cData5693 cData16 :=
  (.bound (.succ .zero))

def cData5857 : List Ty :=
  [cData15, cData5, cData16, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5858 : TypedTerm cData5857 cData15 :=
  (.bound .zero)

def cData5859 : TypedTerm cData5857 cData4 :=
  (.fst cData5858)

def cData5860 : TypedTerm cData5857 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData5861 : TypedTerm cData5857 cData4 :=
  .one

def cData5862 : TypedTerm cData5857 cData5 :=
  (.bound (.succ .zero))

def cData5863 : TypedTerm cData5857 cData4 :=
  (.fst cData5862)

def cData5864 : TypedTerm cData5857 cData5 :=
  (.snd cData5858)

def cData5865 : TypedTerm cData5857 cData4 :=
  (.fst cData5864)

def cData5866 : TypedTerm cData5857 cData4 :=
  (.star cData5865)

def cData5867 : TypedTerm cData5857 cData4 :=
  (.mul cData5863 cData5866)

def cData5868 : TypedTerm cData5857 cData4 :=
  (.snd cData5862)

def cData5869 : TypedTerm cData5857 cData4 :=
  (.snd cData5864)

def cData5870 : TypedTerm cData5857 cData4 :=
  (.star cData5869)

def cData5871 : TypedTerm cData5857 cData4 :=
  (.mul cData5868 cData5870)

def cData5872 : TypedTerm cData5857 cData4 :=
  (.add cData5867 cData5871)

def cData5873 : TypedTerm cData5857 cData4 :=
  (.add cData5861 cData5872)

def cData5874 : TypedTerm cData5857 cData4 :=
  (.mul cData5873 cData5873)

def cData5875 : TypedTerm cData5857 cData4 :=
  (.mul cData5874 cData5873)

def cData5876 : TypedTerm cData5857 cData4 :=
  (.neg cData5872)

def cData5877 : TypedTerm cData5857 cData4 :=
  (.add cData5861 cData5876)

def cData5878 : TypedTerm cData5857 cData4 :=
  (.mul cData5877 cData5877)

def cData5879 : TypedTerm cData5857 cData4 :=
  (.mul cData5878 cData5877)

def cData5880 : TypedTerm cData5857 cData4 :=
  (.inv cData5879)

def cData5881 : TypedTerm cData5857 cData4 :=
  (.ite cData5860 cData5875 cData5880)

def cData5882 : TypedTerm cData5857 cData4 :=
  (.mul cData5859 cData5881)

def cData5883 : TypedTerm cData5693 cData4 :=
  (.sum cData5856 cData5882)

def cData5884 : TypedTerm cData5692 cData6 :=
  (.lam cData5883)

def cData5885 : TypedFormula cData5692 :=
  (.eq cData5855 cData5884)

def cData5886 : TypedFormula cData4244 :=
  (.ex cData16 cData5885)

def cData5887 : TypedTerm cData4253 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData5888 : TypedTerm cData4253 cData11 :=
  (.snd cData5887)

def cData5889 : TypedTerm cData4253 cData10 :=
  (.snd cData5888)

def cData5890 : TypedTerm cData4253 cData5 :=
  (.fst cData5889)

def cData5891 : TypedTerm cData4253 cData4 :=
  (.fst cData5890)

def cData5892 : TypedTerm cData4253 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData5893 : TypedTerm cData4253 cData4 :=
  (.fst cData5892)

def cData5894 : TypedTerm cData4253 cData4 :=
  (.star cData5893)

def cData5895 : TypedTerm cData4253 cData4 :=
  (.mul cData5891 cData5894)

def cData5896 : TypedTerm cData4253 cData4 :=
  (.star cData5891)

def cData5897 : TypedTerm cData4253 cData4 :=
  (.mul cData5893 cData5896)

def cData5898 : TypedTerm cData4253 cData4 :=
  (.neg cData5897)

def cData5899 : TypedTerm cData4253 cData4 :=
  (.add cData5895 cData5898)

def cData5900 : TypedTerm cData4253 cData4 :=
  (.snd cData5890)

def cData5901 : TypedTerm cData4253 cData4 :=
  (.snd cData5892)

def cData5902 : TypedTerm cData4253 cData4 :=
  (.star cData5901)

def cData5903 : TypedTerm cData4253 cData4 :=
  (.mul cData5900 cData5902)

def cData5904 : TypedTerm cData4253 cData4 :=
  (.star cData5900)

def cData5905 : TypedTerm cData4253 cData4 :=
  (.mul cData5901 cData5904)

def cData5906 : TypedTerm cData4253 cData4 :=
  (.neg cData5905)

def cData5907 : TypedTerm cData4253 cData4 :=
  (.add cData5903 cData5906)

def cData5908 : TypedTerm cData4253 cData4 :=
  (.add cData5899 cData5907)

def cData5909 : TypedTerm cData4253 cData4 :=
  (.add cData5899 cData5908)

def cData5910 : TypedTerm cData4253 cData4 :=
  (.mul cData5909 cData4261)

def cData5911 : TypedTerm cData4253 cData4 :=
  (.mul cData5891 cData5902)

def cData5912 : TypedTerm cData4253 cData4 :=
  (.mul cData5893 cData5904)

def cData5913 : TypedTerm cData4253 cData4 :=
  (.neg cData5912)

def cData5914 : TypedTerm cData4253 cData4 :=
  (.add cData5911 cData5913)

def cData5915 : TypedTerm cData4253 cData4 :=
  (.mul cData5914 cData4265)

def cData5916 : TypedTerm cData4253 cData4 :=
  (.add cData5910 cData5915)

def cData5917 : TypedTerm cData4253 cData4 :=
  (.mul cData5900 cData5894)

def cData5918 : TypedTerm cData4253 cData4 :=
  (.mul cData5901 cData5896)

def cData5919 : TypedTerm cData4253 cData4 :=
  (.neg cData5918)

def cData5920 : TypedTerm cData4253 cData4 :=
  (.add cData5917 cData5919)

def cData5921 : TypedTerm cData4253 cData4 :=
  (.mul cData5920 cData4261)

def cData5922 : TypedTerm cData4253 cData4 :=
  (.add cData5907 cData5908)

def cData5923 : TypedTerm cData4253 cData4 :=
  (.mul cData5922 cData4265)

def cData5924 : TypedTerm cData4253 cData4 :=
  (.add cData5921 cData5923)

def cData5925 : TypedTerm cData4253 cData5 :=
  (.pair cData5916 cData5924)

def cData5926 : TypedTerm cData4253 cData15 :=
  (.pair cData4255 cData5925)

def cData5927 : TypedTerm cData4251 cData16 :=
  (.map cData4252 cData5926)

def cData5928 : TypedTerm cData4251 cData4 :=
  (.sum cData5927 cData4278)

def cData5929 : TypedTerm cData4244 cData6 :=
  (.lam cData5928)

def cData5930 : TypedFormula cData4244 :=
  (.eq cData4502 cData5929)

def cData5931 : TypedTerm cData4251 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData5932 : TypedTerm cData4251 cData11 :=
  (.snd cData5931)

def cData5933 : TypedTerm cData4251 cData10 :=
  (.snd cData5932)

def cData5934 : TypedTerm cData4251 cData9 :=
  (.snd cData5933)

def cData5935 : TypedTerm cData4251 cData8 :=
  (.bound (.succ (.succ .zero)))

def cData5936 : TypedTerm cData4251 cData6 :=
  (.app cData5934 cData5935)

def cData5937 : TypedTerm cData4251 cData5 :=
  (.fst cData5933)

def cData5938 : TypedTerm cData4251 cData4 :=
  (.fst cData5937)

def cData5939 : TypedTerm cData4251 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData5940 : TypedTerm cData4251 cData4 :=
  (.fst cData5939)

def cData5941 : TypedTerm cData4251 cData4 :=
  (.star cData5940)

def cData5942 : TypedTerm cData4251 cData4 :=
  (.mul cData5938 cData5941)

def cData5943 : TypedTerm cData4251 cData4 :=
  (.star cData5938)

def cData5944 : TypedTerm cData4251 cData4 :=
  (.mul cData5940 cData5943)

def cData5945 : TypedTerm cData4251 cData4 :=
  (.neg cData5944)

def cData5946 : TypedTerm cData4251 cData4 :=
  (.add cData5942 cData5945)

def cData5947 : TypedTerm cData4251 cData4 :=
  (.snd cData5937)

def cData5948 : TypedTerm cData4251 cData4 :=
  (.snd cData5939)

def cData5949 : TypedTerm cData4251 cData4 :=
  (.star cData5948)

def cData5950 : TypedTerm cData4251 cData4 :=
  (.mul cData5947 cData5949)

def cData5951 : TypedTerm cData4251 cData4 :=
  (.star cData5947)

def cData5952 : TypedTerm cData4251 cData4 :=
  (.mul cData5948 cData5951)

def cData5953 : TypedTerm cData4251 cData4 :=
  (.neg cData5952)

def cData5954 : TypedTerm cData4251 cData4 :=
  (.add cData5950 cData5953)

def cData5955 : TypedTerm cData4251 cData4 :=
  (.add cData5946 cData5954)

def cData5956 : TypedTerm cData4251 cData4 :=
  (.add cData5946 cData5955)

def cData5957 : TypedTerm cData4251 cData4 :=
  (.star cData5956)

def cData5958 : TypedTerm cData4251 cData4 :=
  (.mul cData5957 cData5641)

def cData5959 : TypedTerm cData4251 cData4 :=
  (.mul cData5947 cData5941)

def cData5960 : TypedTerm cData4251 cData4 :=
  (.mul cData5948 cData5943)

def cData5961 : TypedTerm cData4251 cData4 :=
  (.neg cData5960)

def cData5962 : TypedTerm cData4251 cData4 :=
  (.add cData5959 cData5961)

def cData5963 : TypedTerm cData4251 cData4 :=
  (.star cData5962)

def cData5964 : TypedTerm cData4251 cData4 :=
  (.mul cData5963 cData5645)

def cData5965 : TypedTerm cData4251 cData4 :=
  (.add cData5958 cData5964)

def cData5966 : TypedTerm cData4251 cData4 :=
  (.mul cData5938 cData5949)

def cData5967 : TypedTerm cData4251 cData4 :=
  (.mul cData5940 cData5951)

def cData5968 : TypedTerm cData4251 cData4 :=
  (.neg cData5967)

def cData5969 : TypedTerm cData4251 cData4 :=
  (.add cData5966 cData5968)

def cData5970 : TypedTerm cData4251 cData4 :=
  (.star cData5969)

def cData5971 : TypedTerm cData4251 cData4 :=
  (.mul cData5970 cData5641)

def cData5972 : TypedTerm cData4251 cData4 :=
  (.add cData5954 cData5955)

def cData5973 : TypedTerm cData4251 cData4 :=
  (.star cData5972)

def cData5974 : TypedTerm cData4251 cData4 :=
  (.mul cData5973 cData5645)

def cData5975 : TypedTerm cData4251 cData4 :=
  (.add cData5971 cData5974)

def cData5976 : TypedTerm cData4251 cData5 :=
  (.pair cData5965 cData5975)

def cData5977 : TypedTerm cData4251 cData4 :=
  (.app cData5936 cData5976)

def cData5978 : TypedTerm cData4244 cData6 :=
  (.lam cData5977)

def cData5979 : TypedFormula cData4244 :=
  (.eq cData5978 cData5929)

def cData5980 : TypedFormula cData4244 :=
  (.imp cData5979 cData5930)

def cProof48 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.app (.snd (.snd (.snd (.snd (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.lam (.prod .scalar .scalar) (.lam (.prod .scalar .scalar) (.app (.app (.fst (.bound 5)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 1))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 1)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 1))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 1)))))) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.bound 0))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.bound 0)))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.bound 0))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.bound 0)))))))) (.pair (.fst (.snd (.bound 3))) (.pair (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.snd (.fst (.snd (.snd (.bound 3))))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.fst (.fst (.snd (.snd (.bound 3)))))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 3))))) (.star (.fst (.bound 2)))) (.neg (.mul (.fst (.bound 2)) (.star (.fst (.fst (.snd (.snd (.bound 3))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 3))))) (.star (.snd (.bound 2)))) (.neg (.mul (.snd (.bound 2)) (.star (.snd (.fst (.snd (.snd (.bound 3))))))))))) (.snd (.fst (.snd (.snd (.bound 3)))))))) (.lam .index (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 5)))) (.bound 1)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0)))))))))))))))) (.bound 1)) (.lam (.prod .scalar .scalar) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))))))

theorem cAccepted48 : checkTyped inferRule cData4244 cData5691 cData5980 cProof48 = true :=
  by decide +kernel

def cData5981 : TypedFormula cData4244 :=
  (.imp cData5979 cData5979)

def cProof49 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.lam (.prod .scalar .scalar) (.app (.app (.snd (.snd (.snd (.bound 4)))) (.bound 2)) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 4))))) (.star (.fst (.bound 3)))) (.neg (.mul (.fst (.bound 3)) (.star (.fst (.fst (.snd (.snd (.bound 4))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 4))))) (.star (.snd (.bound 3)))) (.neg (.mul (.snd (.bound 3)) (.star (.snd (.fst (.snd (.snd (.bound 4)))))))))))) (.snd (.bound 0))))))) (.lam (.prod .scalar .scalar) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))))))))))))))

theorem cAccepted49 : checkTyped inferRule cData4244 cData5691 cData5981 cProof49 = true :=
  by decide +kernel

def cData5982 : TypedFormula cData4244 :=
  (.eq cData4280 cData4250)

def cProof50 : P :=
  (.hyp 0)

theorem cAccepted50 : checkTyped inferRule cData4244 cData5691 cData4281 cProof50 = true :=
  by decide +kernel

def cProof51 : P :=
  (.eqSymm cProof50)

theorem cAccepted51 : checkTyped inferRule cData4244 cData5691 cData5982 cProof51 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData4244 cData5691 cData4280 cData4250 cProof50 cAccepted50)

def cData5983 : TypedTerm cData4345 cData16 :=
  (.bound (.succ (.succ .zero)))

def cData5984 : List Ty :=
  [cData15, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData5985 : TypedTerm cData5984 cData15 :=
  (.bound .zero)

def cData5986 : TypedTerm cData5984 cData4 :=
  (.fst cData5985)

def cData5987 : TypedTerm cData5984 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData5988 : TypedTerm cData5984 cData4 :=
  .one

def cData5989 : TypedTerm cData5984 cData5 :=
  (.bound (.succ .zero))

def cData5990 : TypedTerm cData5984 cData4 :=
  (.fst cData5989)

def cData5991 : TypedTerm cData5984 cData5 :=
  (.snd cData5985)

def cData5992 : TypedTerm cData5984 cData4 :=
  (.fst cData5991)

def cData5993 : TypedTerm cData5984 cData4 :=
  (.star cData5992)

def cData5994 : TypedTerm cData5984 cData4 :=
  (.mul cData5990 cData5993)

def cData5995 : TypedTerm cData5984 cData4 :=
  (.snd cData5989)

def cData5996 : TypedTerm cData5984 cData4 :=
  (.snd cData5991)

def cData5997 : TypedTerm cData5984 cData4 :=
  (.star cData5996)

def cData5998 : TypedTerm cData5984 cData4 :=
  (.mul cData5995 cData5997)

def cData5999 : TypedTerm cData5984 cData4 :=
  (.add cData5994 cData5998)

def cData6000 : TypedTerm cData5984 cData4 :=
  (.add cData5988 cData5999)

def cData6001 : TypedTerm cData5984 cData4 :=
  (.mul cData6000 cData6000)

def cData6002 : TypedTerm cData5984 cData4 :=
  (.mul cData6001 cData6000)

def cData6003 : TypedTerm cData5984 cData4 :=
  (.neg cData5999)

def cData6004 : TypedTerm cData5984 cData4 :=
  (.add cData5988 cData6003)

def cData6005 : TypedTerm cData5984 cData4 :=
  (.mul cData6004 cData6004)

def cData6006 : TypedTerm cData5984 cData4 :=
  (.mul cData6005 cData6004)

def cData6007 : TypedTerm cData5984 cData4 :=
  (.inv cData6006)

def cData6008 : TypedTerm cData5984 cData4 :=
  (.ite cData5987 cData6002 cData6007)

def cData6009 : TypedTerm cData5984 cData4 :=
  (.mul cData5986 cData6008)

def cData6010 : TypedTerm cData4345 cData4 :=
  (.sum cData5983 cData6009)

def cData6011 : TypedTerm cData4251 cData6 :=
  (.lam cData6010)

def cData6012 : TypedTerm cData4251 cData4 :=
  (.app cData6011 cData5976)

def cData6013 : TypedTerm cData4244 cData6 :=
  (.lam cData6012)

def cData6014 : TypedFormula cData4244 :=
  (.eq cData6013 cData5929)

def cData6015 : TypedFormula cData4251 :=
  (.eq cData5936 cData6011)

def cData6016 : TypedTerm cData4251 cData4 :=
  (.mul cData5943 cData5940)

def cData6017 : TypedTerm cData4251 cData4 :=
  (.mul cData5951 cData5948)

def cData6018 : TypedTerm cData4251 cData4 :=
  (.add cData6016 cData6017)

def cData6019 : TypedFormula cData4251 :=
  (.eq cData6018 cData5648)

def cData6020 : TypedTerm cData4251 cData4 :=
  (.mul cData5938 cData5948)

def cData6021 : TypedTerm cData4251 cData4 :=
  (.mul cData5947 cData5940)

def cData6022 : TypedTerm cData4251 cData4 :=
  (.neg cData6021)

def cData6023 : TypedTerm cData4251 cData4 :=
  (.add cData6020 cData6022)

def cData6024 : TypedTerm cData4251 cData4 :=
  (.fst cData5932)

def cData6025 : TypedFormula cData4251 :=
  (.eq cData6023 cData6024)

def cData6026 : TypedFormula cData4251 :=
  (.conj cData6019 cData6025)

def cData6027 : TypedTerm cData4251 cData7 :=
  (.fst cData5931)

def cData6028 : List Ty :=
  [cData5, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6029 : TypedTerm cData6028 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6030 : TypedTerm cData6028 cData4 :=
  .one

def cData6031 : TypedTerm cData6028 cData5 :=
  (.bound (.succ .zero))

def cData6032 : TypedTerm cData6028 cData4 :=
  (.fst cData6031)

def cData6033 : TypedTerm cData6028 cData5 :=
  (.bound .zero)

def cData6034 : TypedTerm cData6028 cData4 :=
  (.fst cData6033)

def cData6035 : TypedTerm cData6028 cData4 :=
  (.star cData6034)

def cData6036 : TypedTerm cData6028 cData4 :=
  (.mul cData6032 cData6035)

def cData6037 : TypedTerm cData6028 cData4 :=
  (.snd cData6031)

def cData6038 : TypedTerm cData6028 cData4 :=
  (.snd cData6033)

def cData6039 : TypedTerm cData6028 cData4 :=
  (.star cData6038)

def cData6040 : TypedTerm cData6028 cData4 :=
  (.mul cData6037 cData6039)

def cData6041 : TypedTerm cData6028 cData4 :=
  (.add cData6036 cData6040)

def cData6042 : TypedTerm cData6028 cData4 :=
  (.add cData6030 cData6041)

def cData6043 : TypedTerm cData6028 cData4 :=
  (.mul cData6042 cData6042)

def cData6044 : TypedTerm cData6028 cData4 :=
  (.mul cData6043 cData6042)

def cData6045 : TypedTerm cData6028 cData4 :=
  (.neg cData6041)

def cData6046 : TypedTerm cData6028 cData4 :=
  (.add cData6030 cData6045)

def cData6047 : TypedTerm cData6028 cData4 :=
  (.mul cData6046 cData6046)

def cData6048 : TypedTerm cData6028 cData4 :=
  (.mul cData6047 cData6046)

def cData6049 : TypedTerm cData6028 cData4 :=
  (.inv cData6048)

def cData6050 : TypedTerm cData6028 cData4 :=
  (.ite cData6029 cData6044 cData6049)

def cData6051 : TypedTerm cData4345 cData6 :=
  (.lam cData6050)

def cData6052 : TypedTerm cData4251 cData7 :=
  (.lam cData6051)

def cData6053 : TypedFormula cData4251 :=
  (.eq cData6027 cData6052)

def cData6054 : TypedTerm cData4251 cData4 :=
  (.star cData6024)

def cData6055 : TypedTerm cData4251 cData4 :=
  (.mul cData6054 cData6024)

def cData6056 : TypedTerm cData4251 cData4 :=
  .one

def cData6057 : TypedFormula cData4251 :=
  (.eq cData6055 cData6056)

def cData6058 : TypedTerm cData4251 cData4 :=
  (.mul cData5943 cData5938)

def cData6059 : TypedTerm cData4251 cData4 :=
  (.mul cData5951 cData5947)

def cData6060 : TypedTerm cData4251 cData4 :=
  (.add cData6058 cData6059)

def cData6061 : TypedFormula cData4251 :=
  (.eq cData6060 cData6056)

def cData6062 : TypedFormula cData4251 :=
  (.conj cData6057 cData6061)

def cData6063 : TypedFormula cData4251 :=
  (.conj cData6053 cData6062)

def cData6064 : List Ty :=
  [cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6065 : List Ty :=
  [cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6066 : TypedTerm cData6065 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6067 : TypedTerm cData6065 cData11 :=
  (.snd cData6066)

def cData6068 : TypedTerm cData6065 cData10 :=
  (.snd cData6067)

def cData6069 : TypedTerm cData6065 cData9 :=
  (.snd cData6068)

def cData6070 : TypedTerm cData6065 cData8 :=
  (.bound (.succ .zero))

def cData6071 : TypedTerm cData6065 cData6 :=
  (.app cData6069 cData6070)

def cData6072 : List Ty :=
  [cData5, cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6073 : TypedTerm cData6072 cData16 :=
  (.bound (.succ .zero))

def cData6074 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6075 : TypedTerm cData6074 cData15 :=
  (.bound .zero)

def cData6076 : TypedTerm cData6074 cData4 :=
  (.fst cData6075)

def cData6077 : TypedTerm cData6074 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData6078 : TypedTerm cData6074 cData4 :=
  .one

def cData6079 : TypedTerm cData6074 cData5 :=
  (.bound (.succ .zero))

def cData6080 : TypedTerm cData6074 cData4 :=
  (.fst cData6079)

def cData6081 : TypedTerm cData6074 cData5 :=
  (.snd cData6075)

def cData6082 : TypedTerm cData6074 cData4 :=
  (.fst cData6081)

def cData6083 : TypedTerm cData6074 cData4 :=
  (.star cData6082)

def cData6084 : TypedTerm cData6074 cData4 :=
  (.mul cData6080 cData6083)

def cData6085 : TypedTerm cData6074 cData4 :=
  (.snd cData6079)

def cData6086 : TypedTerm cData6074 cData4 :=
  (.snd cData6081)

def cData6087 : TypedTerm cData6074 cData4 :=
  (.star cData6086)

def cData6088 : TypedTerm cData6074 cData4 :=
  (.mul cData6085 cData6087)

def cData6089 : TypedTerm cData6074 cData4 :=
  (.add cData6084 cData6088)

def cData6090 : TypedTerm cData6074 cData4 :=
  (.add cData6078 cData6089)

def cData6091 : TypedTerm cData6074 cData4 :=
  (.mul cData6090 cData6090)

def cData6092 : TypedTerm cData6074 cData4 :=
  (.mul cData6091 cData6090)

def cData6093 : TypedTerm cData6074 cData4 :=
  (.neg cData6089)

def cData6094 : TypedTerm cData6074 cData4 :=
  (.add cData6078 cData6093)

def cData6095 : TypedTerm cData6074 cData4 :=
  (.mul cData6094 cData6094)

def cData6096 : TypedTerm cData6074 cData4 :=
  (.mul cData6095 cData6094)

def cData6097 : TypedTerm cData6074 cData4 :=
  (.inv cData6096)

def cData6098 : TypedTerm cData6074 cData4 :=
  (.ite cData6077 cData6092 cData6097)

def cData6099 : TypedTerm cData6074 cData4 :=
  (.mul cData6076 cData6098)

def cData6100 : TypedTerm cData6072 cData4 :=
  (.sum cData6073 cData6099)

def cData6101 : TypedTerm cData6065 cData6 :=
  (.lam cData6100)

def cData6102 : TypedFormula cData6065 :=
  (.eq cData6071 cData6101)

def cData6103 : TypedFormula cData6064 :=
  (.ex cData16 cData6102)

def cData6104 : TypedFormula cData4251 :=
  (.all cData8 cData6103)

def cData6105 : TypedTerm cData4251 cData4 :=
  (.fst cData5657)

def cData6106 : TypedTerm cData4251 cData4 :=
  (.mul cData5639 cData6105)

def cData6107 : TypedTerm cData4251 cData4 :=
  (.snd cData5657)

def cData6108 : TypedTerm cData4251 cData4 :=
  (.mul cData5644 cData6107)

def cData6109 : TypedTerm cData4251 cData4 :=
  (.add cData6106 cData6108)

def cData6110 : TypedFormula cData4251 :=
  (.eq cData6109 cData5648)

def cData6111 : TypedTerm cData4251 cData4 :=
  (.mul cData5638 cData6107)

def cData6112 : TypedTerm cData4251 cData4 :=
  (.mul cData5643 cData6105)

def cData6113 : TypedTerm cData4251 cData4 :=
  (.neg cData6112)

def cData6114 : TypedTerm cData4251 cData4 :=
  (.add cData6111 cData6113)

def cData6115 : TypedFormula cData4251 :=
  (.eq cData6114 cData5654)

def cData6116 : TypedFormula cData4251 :=
  (.conj cData6110 cData6115)

def cData6117 : TypedTerm cData4345 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6118 : TypedTerm cData4345 cData11 :=
  (.snd cData6117)

def cData6119 : TypedTerm cData4345 cData10 :=
  (.snd cData6118)

def cData6120 : TypedTerm cData4345 cData5 :=
  (.fst cData6119)

def cData6121 : TypedTerm cData4345 cData4 :=
  (.fst cData6120)

def cData6122 : TypedTerm cData4345 cData4 :=
  (.star cData6121)

def cData6123 : TypedTerm cData4345 cData4 :=
  (.mul cData6122 cData4391)

def cData6124 : TypedTerm cData4345 cData4 :=
  (.snd cData6120)

def cData6125 : TypedTerm cData4345 cData4 :=
  (.star cData6124)

def cData6126 : TypedTerm cData4345 cData4 :=
  (.mul cData6125 cData4393)

def cData6127 : TypedTerm cData4345 cData4 :=
  (.add cData6123 cData6126)

def cData6128 : TypedTerm cData4345 cData4 :=
  .zero

def cData6129 : TypedFormula cData4345 :=
  (.eq cData6127 cData6128)

def cData6130 : TypedTerm cData4345 cData4 :=
  (.mul cData6121 cData4393)

def cData6131 : TypedTerm cData4345 cData4 :=
  (.mul cData6124 cData4391)

def cData6132 : TypedTerm cData4345 cData4 :=
  (.neg cData6131)

def cData6133 : TypedTerm cData4345 cData4 :=
  (.add cData6130 cData6132)

def cData6134 : TypedTerm cData4345 cData4 :=
  (.fst cData6118)

def cData6135 : TypedFormula cData4345 :=
  (.eq cData6133 cData6134)

def cData6136 : TypedFormula cData4345 :=
  (.conj cData6129 cData6135)

def cData6137 : TypedTerm cData4345 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6138 : TypedFormula cData4345 :=
  (.eq cData4390 cData6137)

def cData6139 : TypedFormula cData4345 :=
  (.imp cData6136 cData6138)

def cData6140 : TypedFormula cData4251 :=
  (.all cData5 cData6139)

def cData6141 : TypedFormula cData4251 :=
  (.conj cData6116 cData6140)

def cData6142 : TypedTerm cData6065 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData6143 : TypedTerm cData6065 cData11 :=
  (.snd cData6142)

def cData6144 : TypedTerm cData6065 cData10 :=
  (.snd cData6143)

def cData6145 : TypedTerm cData6065 cData9 :=
  (.snd cData6144)

def cData6146 : TypedTerm cData6065 cData6 :=
  (.app cData6145 cData6070)

def cData6147 : TypedTerm cData6074 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData6148 : TypedTerm cData6074 cData4 :=
  (.ite cData6147 cData6092 cData6097)

def cData6149 : TypedTerm cData6074 cData4 :=
  (.mul cData6076 cData6148)

def cData6150 : TypedTerm cData6072 cData4 :=
  (.sum cData6073 cData6149)

def cData6151 : TypedTerm cData6065 cData6 :=
  (.lam cData6150)

def cData6152 : TypedFormula cData6065 :=
  (.eq cData6146 cData6151)

def cData6153 : TypedFormula cData6064 :=
  (.ex cData16 cData6152)

def cData6154 : TypedFormula cData4251 :=
  (.all cData8 cData6153)

def cData6155 : TypedTerm cData4251 cData7 :=
  (.fst cData5634)

def cData6156 : TypedTerm cData6028 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData6157 : TypedTerm cData6028 cData4 :=
  (.ite cData6156 cData6044 cData6049)

def cData6158 : TypedTerm cData4345 cData6 :=
  (.lam cData6157)

def cData6159 : TypedTerm cData4251 cData7 :=
  (.lam cData6158)

def cData6160 : TypedFormula cData4251 :=
  (.eq cData6155 cData6159)

def cData6161 : TypedTerm cData4251 cData4 :=
  (.star cData5654)

def cData6162 : TypedTerm cData4251 cData4 :=
  (.mul cData6161 cData5654)

def cData6163 : TypedFormula cData4251 :=
  (.eq cData6162 cData6056)

def cData6164 : TypedTerm cData4251 cData4 :=
  (.mul cData5639 cData5638)

def cData6165 : TypedTerm cData4251 cData4 :=
  (.mul cData5644 cData5643)

def cData6166 : TypedTerm cData4251 cData4 :=
  (.add cData6164 cData6165)

def cData6167 : TypedFormula cData4251 :=
  (.eq cData6166 cData6056)

def cData6168 : TypedFormula cData4251 :=
  (.conj cData6163 cData6167)

def cData6169 : TypedFormula cData4251 :=
  (.conj cData6160 cData6168)

def cData6170 : TypedFormula cData4251 :=
  (.conj cData6154 cData6169)

def cData6171 : List (TypedFormula cData4251) :=
  [cData6015, cData6026, cData6063, cData6104, cData6141, cData6170]

def cData6172 : TypedTerm cData6028 cData16 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6173 : List Ty :=
  [cData15, cData5, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6174 : TypedTerm cData6173 cData15 :=
  (.bound .zero)

def cData6175 : TypedTerm cData6173 cData4 :=
  (.fst cData6174)

def cData6176 : TypedTerm cData6173 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6177 : TypedTerm cData6173 cData4 :=
  .one

def cData6178 : TypedTerm cData6173 cData5 :=
  (.bound (.succ .zero))

def cData6179 : TypedTerm cData6173 cData4 :=
  (.fst cData6178)

def cData6180 : TypedTerm cData6173 cData5 :=
  (.snd cData6174)

def cData6181 : TypedTerm cData6173 cData4 :=
  (.fst cData6180)

def cData6182 : TypedTerm cData6173 cData4 :=
  (.star cData6181)

def cData6183 : TypedTerm cData6173 cData4 :=
  (.mul cData6179 cData6182)

def cData6184 : TypedTerm cData6173 cData4 :=
  (.snd cData6178)

def cData6185 : TypedTerm cData6173 cData4 :=
  (.snd cData6180)

def cData6186 : TypedTerm cData6173 cData4 :=
  (.star cData6185)

def cData6187 : TypedTerm cData6173 cData4 :=
  (.mul cData6184 cData6186)

def cData6188 : TypedTerm cData6173 cData4 :=
  (.add cData6183 cData6187)

def cData6189 : TypedTerm cData6173 cData4 :=
  (.add cData6177 cData6188)

def cData6190 : TypedTerm cData6173 cData4 :=
  (.mul cData6189 cData6189)

def cData6191 : TypedTerm cData6173 cData4 :=
  (.mul cData6190 cData6189)

def cData6192 : TypedTerm cData6173 cData4 :=
  (.neg cData6188)

def cData6193 : TypedTerm cData6173 cData4 :=
  (.add cData6177 cData6192)

def cData6194 : TypedTerm cData6173 cData4 :=
  (.mul cData6193 cData6193)

def cData6195 : TypedTerm cData6173 cData4 :=
  (.mul cData6194 cData6193)

def cData6196 : TypedTerm cData6173 cData4 :=
  (.inv cData6195)

def cData6197 : TypedTerm cData6173 cData4 :=
  (.ite cData6176 cData6191 cData6196)

def cData6198 : TypedTerm cData6173 cData4 :=
  (.mul cData6175 cData6197)

def cData6199 : TypedTerm cData6028 cData4 :=
  (.sum cData6172 cData6198)

def cData6200 : TypedTerm cData4345 cData6 :=
  (.lam cData6199)

def cData6201 : TypedTerm cData4345 cData4 :=
  (.star cData4369)

def cData6202 : TypedTerm cData4345 cData4 :=
  (.mul cData6201 cData4391)

def cData6203 : TypedTerm cData4345 cData4 :=
  (.star cData4383)

def cData6204 : TypedTerm cData4345 cData4 :=
  (.mul cData6203 cData4393)

def cData6205 : TypedTerm cData4345 cData4 :=
  (.add cData6202 cData6204)

def cData6206 : TypedTerm cData4345 cData4 :=
  (.star cData4376)

def cData6207 : TypedTerm cData4345 cData4 :=
  (.mul cData6206 cData4391)

def cData6208 : TypedTerm cData4345 cData4 :=
  (.star cData4385)

def cData6209 : TypedTerm cData4345 cData4 :=
  (.mul cData6208 cData4393)

def cData6210 : TypedTerm cData4345 cData4 :=
  (.add cData6207 cData6209)

def cData6211 : TypedTerm cData4345 cData5 :=
  (.pair cData6205 cData6210)

def cData6212 : TypedTerm cData4345 cData4 :=
  (.app cData6200 cData6211)

def cData6213 : TypedTerm cData4251 cData6 :=
  (.lam cData6212)

def cData6214 : TypedTerm cData4251 cData4 :=
  (.app cData6213 cData5640)

def cData6215 : TypedTerm cData5984 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6216 : TypedTerm cData5984 cData11 :=
  (.snd cData6215)

def cData6217 : TypedTerm cData5984 cData10 :=
  (.snd cData6216)

def cData6218 : TypedTerm cData5984 cData5 :=
  (.fst cData6217)

def cData6219 : TypedTerm cData5984 cData4 :=
  (.fst cData6218)

def cData6220 : TypedTerm cData5984 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6221 : TypedTerm cData5984 cData4 :=
  (.fst cData6220)

def cData6222 : TypedTerm cData5984 cData4 :=
  (.star cData6221)

def cData6223 : TypedTerm cData5984 cData4 :=
  (.mul cData6219 cData6222)

def cData6224 : TypedTerm cData5984 cData4 :=
  (.star cData6219)

def cData6225 : TypedTerm cData5984 cData4 :=
  (.mul cData6221 cData6224)

def cData6226 : TypedTerm cData5984 cData4 :=
  (.neg cData6225)

def cData6227 : TypedTerm cData5984 cData4 :=
  (.add cData6223 cData6226)

def cData6228 : TypedTerm cData5984 cData4 :=
  (.snd cData6218)

def cData6229 : TypedTerm cData5984 cData4 :=
  (.snd cData6220)

def cData6230 : TypedTerm cData5984 cData4 :=
  (.star cData6229)

def cData6231 : TypedTerm cData5984 cData4 :=
  (.mul cData6228 cData6230)

def cData6232 : TypedTerm cData5984 cData4 :=
  (.star cData6228)

def cData6233 : TypedTerm cData5984 cData4 :=
  (.mul cData6229 cData6232)

def cData6234 : TypedTerm cData5984 cData4 :=
  (.neg cData6233)

def cData6235 : TypedTerm cData5984 cData4 :=
  (.add cData6231 cData6234)

def cData6236 : TypedTerm cData5984 cData4 :=
  (.add cData6227 cData6235)

def cData6237 : TypedTerm cData5984 cData4 :=
  (.add cData6227 cData6236)

def cData6238 : TypedTerm cData5984 cData4 :=
  (.mul cData6237 cData5992)

def cData6239 : TypedTerm cData5984 cData4 :=
  (.mul cData6219 cData6230)

def cData6240 : TypedTerm cData5984 cData4 :=
  (.mul cData6221 cData6232)

def cData6241 : TypedTerm cData5984 cData4 :=
  (.neg cData6240)

def cData6242 : TypedTerm cData5984 cData4 :=
  (.add cData6239 cData6241)

def cData6243 : TypedTerm cData5984 cData4 :=
  (.mul cData6242 cData5996)

def cData6244 : TypedTerm cData5984 cData4 :=
  (.add cData6238 cData6243)

def cData6245 : TypedTerm cData5984 cData4 :=
  (.mul cData6228 cData6222)

def cData6246 : TypedTerm cData5984 cData4 :=
  (.mul cData6229 cData6224)

def cData6247 : TypedTerm cData5984 cData4 :=
  (.neg cData6246)

def cData6248 : TypedTerm cData5984 cData4 :=
  (.add cData6245 cData6247)

def cData6249 : TypedTerm cData5984 cData4 :=
  (.mul cData6248 cData5992)

def cData6250 : TypedTerm cData5984 cData4 :=
  (.add cData6235 cData6236)

def cData6251 : TypedTerm cData5984 cData4 :=
  (.mul cData6250 cData5996)

def cData6252 : TypedTerm cData5984 cData4 :=
  (.add cData6249 cData6251)

def cData6253 : TypedTerm cData5984 cData5 :=
  (.pair cData6244 cData6252)

def cData6254 : TypedTerm cData5984 cData15 :=
  (.pair cData5986 cData6253)

def cData6255 : TypedTerm cData4345 cData16 :=
  (.map cData5983 cData6254)

def cData6256 : TypedTerm cData4345 cData4 :=
  (.sum cData6255 cData6009)

def cData6257 : TypedTerm cData4251 cData6 :=
  (.lam cData6256)

def cData6258 : TypedTerm cData4251 cData4 :=
  (.app cData6257 cData5640)

def cData6259 : TypedFormula cData4251 :=
  (.eq cData6214 cData6258)

def cData6260 : TypedTerm cData4253 cData4 :=
  (.star cData5909)

def cData6261 : TypedTerm cData4253 cData4 :=
  (.mul cData6260 cData4259)

def cData6262 : TypedTerm cData4253 cData4 :=
  (.star cData5920)

def cData6263 : TypedTerm cData4253 cData4 :=
  (.mul cData6262 cData4264)

def cData6264 : TypedTerm cData4253 cData4 :=
  (.add cData6261 cData6263)

def cData6265 : TypedTerm cData4253 cData4 :=
  (.mul cData6264 cData4262)

def cData6266 : TypedTerm cData4253 cData4 :=
  (.star cData5914)

def cData6267 : TypedTerm cData4253 cData4 :=
  (.mul cData6266 cData4259)

def cData6268 : TypedTerm cData4253 cData4 :=
  (.star cData5922)

def cData6269 : TypedTerm cData4253 cData4 :=
  (.mul cData6268 cData4264)

def cData6270 : TypedTerm cData4253 cData4 :=
  (.add cData6267 cData6269)

def cData6271 : TypedTerm cData4253 cData4 :=
  (.mul cData6270 cData4266)

def cData6272 : TypedTerm cData4253 cData4 :=
  (.add cData6265 cData6271)

def cData6273 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData6272)

def cData6274 : TypedTerm cData4253 cData4 :=
  (.mul cData6273 cData6273)

def cData6275 : TypedTerm cData4253 cData4 :=
  (.mul cData6274 cData6273)

def cData6276 : TypedTerm cData4253 cData4 :=
  (.neg cData6272)

def cData6277 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData6276)

def cData6278 : TypedTerm cData4253 cData4 :=
  (.mul cData6277 cData6277)

def cData6279 : TypedTerm cData4253 cData4 :=
  (.mul cData6278 cData6277)

def cData6280 : TypedTerm cData4253 cData4 :=
  (.inv cData6279)

def cData6281 : TypedTerm cData4253 cData4 :=
  (.ite cData4256 cData6275 cData6280)

def cData6282 : TypedTerm cData4253 cData4 :=
  (.mul cData4255 cData6281)

def cData6283 : TypedTerm cData4251 cData4 :=
  (.sum cData4252 cData6282)

def cData6284 : TypedFormula cData4251 :=
  (.eq cData6283 cData5928)

def cData6285 : TypedFormula cData4251 :=
  (.imp cData6284 cData6259)

def cProof52 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 48 (.eq (.app (.lam (.prod .scalar .scalar) (.app (.lam (.prod .scalar .scalar) (.sum (.bound 3) (.mul (.fst (.bound 0)) (.ite (.bound 8) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))) (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 0))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 0)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 0))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 0))))))) (.bound 0)) (.app (.lam (.prod .scalar .scalar) (.sum (.map (.bound 2) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 6))))) (.star (.fst (.bound 5)))) (.neg (.mul (.fst (.bound 5)) (.star (.fst (.fst (.snd (.snd (.bound 6))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 6))))) (.star (.snd (.bound 5)))) (.neg (.mul (.snd (.bound 5)) (.star (.snd (.fst (.snd (.snd (.bound 6))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))) (.bound 0))))))))

theorem cAccepted52 : checkTyped inferRule cData4251 cData6171 cData6285 cProof52 = true :=
  by decide +kernel

def cData6286 : TypedTerm cData4253 cData5 :=
  (.pair cData6264 cData6270)

def cData6287 : TypedTerm cData4253 cData4 :=
  (.fst cData6286)

def cData6288 : TypedTerm cData4253 cData4 :=
  (.mul cData6287 cData4262)

def cData6289 : TypedTerm cData4253 cData4 :=
  (.snd cData6286)

def cData6290 : TypedTerm cData4253 cData4 :=
  (.mul cData6289 cData4266)

def cData6291 : TypedTerm cData4253 cData4 :=
  (.add cData6288 cData6290)

def cData6292 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData6291)

def cData6293 : TypedTerm cData4253 cData4 :=
  (.mul cData6292 cData6292)

def cData6294 : TypedTerm cData4253 cData4 :=
  (.mul cData6293 cData6292)

def cData6295 : TypedTerm cData4253 cData4 :=
  (.neg cData6291)

def cData6296 : TypedTerm cData4253 cData4 :=
  (.add cData4257 cData6295)

def cData6297 : TypedTerm cData4253 cData4 :=
  (.mul cData6296 cData6296)

def cData6298 : TypedTerm cData4253 cData4 :=
  (.mul cData6297 cData6296)

def cData6299 : TypedTerm cData4253 cData4 :=
  (.inv cData6298)

def cData6300 : TypedTerm cData4253 cData4 :=
  (.ite cData4256 cData6294 cData6299)

def cData6301 : TypedTerm cData4253 cData4 :=
  (.mul cData4255 cData6300)

def cData6302 : TypedTerm cData4251 cData4 :=
  (.sum cData4252 cData6301)

def cData6303 : TypedFormula cData4251 :=
  (.eq cData6302 cData5928)

def cData6304 : TypedFormula cData4251 :=
  (.imp cData6303 cData6284)

def cProof53 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 (.eq (.sum (.bound 1) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.fst (.bound 1))) (.mul (.star (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5)))))))))) (.snd (.bound 1)))) (.add (.mul (.star (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))) (.fst (.bound 1))) (.mul (.star (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5)))))))))))) (.snd (.bound 1)))))) (.star (.snd (.snd (.bound 0))))))))))))) (.sum (.map (.bound 1) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.snd (.snd (.bound 0))))) (.add (.mul (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.fst (.snd (.bound 0)))) (.mul (.add (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))) (.add (.add (.mul (.fst (.fst (.snd (.snd (.bound 5))))) (.star (.fst (.bound 4)))) (.neg (.mul (.fst (.bound 4)) (.star (.fst (.fst (.snd (.snd (.bound 5))))))))) (.add (.mul (.snd (.fst (.snd (.snd (.bound 5))))) (.star (.snd (.bound 4)))) (.neg (.mul (.snd (.bound 4)) (.star (.snd (.fst (.snd (.snd (.bound 5))))))))))) (.snd (.snd (.bound 0)))))))) (.mul (.fst (.bound 0)) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 1)) (.star (.snd (.snd (.bound 0)))))))))))))))))))

theorem cAccepted53 : checkTyped inferRule cData4251 cData6171 cData6304 cProof53 = true :=
  by decide +kernel

def cData6305 : TypedFormula cData4251 :=
  (.eq cData5928 cData6302)

def cData6306 : List Ty :=
  [cData16, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6307 : TypedTerm cData6306 cData16 :=
  (.bound .zero)

def cData6308 : List Ty :=
  [cData15, cData16, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6309 : TypedTerm cData6308 cData15 :=
  (.bound .zero)

def cData6310 : TypedTerm cData6308 cData4 :=
  (.fst cData6309)

def cData6311 : TypedTerm cData6308 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6312 : TypedTerm cData6308 cData11 :=
  (.snd cData6311)

def cData6313 : TypedTerm cData6308 cData10 :=
  (.snd cData6312)

def cData6314 : TypedTerm cData6308 cData5 :=
  (.fst cData6313)

def cData6315 : TypedTerm cData6308 cData4 :=
  (.fst cData6314)

def cData6316 : TypedTerm cData6308 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6317 : TypedTerm cData6308 cData4 :=
  (.fst cData6316)

def cData6318 : TypedTerm cData6308 cData4 :=
  (.star cData6317)

def cData6319 : TypedTerm cData6308 cData4 :=
  (.mul cData6315 cData6318)

def cData6320 : TypedTerm cData6308 cData4 :=
  (.star cData6315)

def cData6321 : TypedTerm cData6308 cData4 :=
  (.mul cData6317 cData6320)

def cData6322 : TypedTerm cData6308 cData4 :=
  (.neg cData6321)

def cData6323 : TypedTerm cData6308 cData4 :=
  (.add cData6319 cData6322)

def cData6324 : TypedTerm cData6308 cData4 :=
  (.snd cData6314)

def cData6325 : TypedTerm cData6308 cData4 :=
  (.snd cData6316)

def cData6326 : TypedTerm cData6308 cData4 :=
  (.star cData6325)

def cData6327 : TypedTerm cData6308 cData4 :=
  (.mul cData6324 cData6326)

def cData6328 : TypedTerm cData6308 cData4 :=
  (.star cData6324)

def cData6329 : TypedTerm cData6308 cData4 :=
  (.mul cData6325 cData6328)

def cData6330 : TypedTerm cData6308 cData4 :=
  (.neg cData6329)

def cData6331 : TypedTerm cData6308 cData4 :=
  (.add cData6327 cData6330)

def cData6332 : TypedTerm cData6308 cData4 :=
  (.add cData6323 cData6331)

def cData6333 : TypedTerm cData6308 cData4 :=
  (.add cData6323 cData6332)

def cData6334 : TypedTerm cData6308 cData5 :=
  (.snd cData6309)

def cData6335 : TypedTerm cData6308 cData4 :=
  (.fst cData6334)

def cData6336 : TypedTerm cData6308 cData4 :=
  (.mul cData6333 cData6335)

def cData6337 : TypedTerm cData6308 cData4 :=
  (.mul cData6315 cData6326)

def cData6338 : TypedTerm cData6308 cData4 :=
  (.mul cData6317 cData6328)

def cData6339 : TypedTerm cData6308 cData4 :=
  (.neg cData6338)

def cData6340 : TypedTerm cData6308 cData4 :=
  (.add cData6337 cData6339)

def cData6341 : TypedTerm cData6308 cData4 :=
  (.snd cData6334)

def cData6342 : TypedTerm cData6308 cData4 :=
  (.mul cData6340 cData6341)

def cData6343 : TypedTerm cData6308 cData4 :=
  (.add cData6336 cData6342)

def cData6344 : TypedTerm cData6308 cData4 :=
  (.mul cData6324 cData6318)

def cData6345 : TypedTerm cData6308 cData4 :=
  (.mul cData6325 cData6320)

def cData6346 : TypedTerm cData6308 cData4 :=
  (.neg cData6345)

def cData6347 : TypedTerm cData6308 cData4 :=
  (.add cData6344 cData6346)

def cData6348 : TypedTerm cData6308 cData4 :=
  (.mul cData6347 cData6335)

def cData6349 : TypedTerm cData6308 cData4 :=
  (.add cData6331 cData6332)

def cData6350 : TypedTerm cData6308 cData4 :=
  (.mul cData6349 cData6341)

def cData6351 : TypedTerm cData6308 cData4 :=
  (.add cData6348 cData6350)

def cData6352 : TypedTerm cData6308 cData5 :=
  (.pair cData6343 cData6351)

def cData6353 : TypedTerm cData6308 cData15 :=
  (.pair cData6310 cData6352)

def cData6354 : TypedTerm cData6306 cData16 :=
  (.map cData6307 cData6353)

def cData6355 : TypedTerm cData6308 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6356 : TypedTerm cData6308 cData4 :=
  .one

def cData6357 : TypedTerm cData6308 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6358 : TypedTerm cData6308 cData4 :=
  (.fst cData6357)

def cData6359 : TypedTerm cData6308 cData4 :=
  (.star cData6335)

def cData6360 : TypedTerm cData6308 cData4 :=
  (.mul cData6358 cData6359)

def cData6361 : TypedTerm cData6308 cData4 :=
  (.snd cData6357)

def cData6362 : TypedTerm cData6308 cData4 :=
  (.star cData6341)

def cData6363 : TypedTerm cData6308 cData4 :=
  (.mul cData6361 cData6362)

def cData6364 : TypedTerm cData6308 cData4 :=
  (.add cData6360 cData6363)

def cData6365 : TypedTerm cData6308 cData4 :=
  (.add cData6356 cData6364)

def cData6366 : TypedTerm cData6308 cData4 :=
  (.mul cData6365 cData6365)

def cData6367 : TypedTerm cData6308 cData4 :=
  (.mul cData6366 cData6365)

def cData6368 : TypedTerm cData6308 cData4 :=
  (.neg cData6364)

def cData6369 : TypedTerm cData6308 cData4 :=
  (.add cData6356 cData6368)

def cData6370 : TypedTerm cData6308 cData4 :=
  (.mul cData6369 cData6369)

def cData6371 : TypedTerm cData6308 cData4 :=
  (.mul cData6370 cData6369)

def cData6372 : TypedTerm cData6308 cData4 :=
  (.inv cData6371)

def cData6373 : TypedTerm cData6308 cData4 :=
  (.ite cData6355 cData6367 cData6372)

def cData6374 : TypedTerm cData6308 cData4 :=
  (.mul cData6310 cData6373)

def cData6375 : TypedTerm cData6306 cData4 :=
  (.sum cData6354 cData6374)

def cData6376 : TypedTerm cData6308 cData4 :=
  (.star cData6333)

def cData6377 : TypedTerm cData6308 cData4 :=
  (.mul cData6376 cData6358)

def cData6378 : TypedTerm cData6308 cData4 :=
  (.star cData6347)

def cData6379 : TypedTerm cData6308 cData4 :=
  (.mul cData6378 cData6361)

def cData6380 : TypedTerm cData6308 cData4 :=
  (.add cData6377 cData6379)

def cData6381 : TypedTerm cData6308 cData4 :=
  (.star cData6340)

def cData6382 : TypedTerm cData6308 cData4 :=
  (.mul cData6381 cData6358)

def cData6383 : TypedTerm cData6308 cData4 :=
  (.star cData6349)

def cData6384 : TypedTerm cData6308 cData4 :=
  (.mul cData6383 cData6361)

def cData6385 : TypedTerm cData6308 cData4 :=
  (.add cData6382 cData6384)

def cData6386 : TypedTerm cData6308 cData5 :=
  (.pair cData6380 cData6385)

def cData6387 : TypedTerm cData6308 cData4 :=
  (.fst cData6386)

def cData6388 : TypedTerm cData6308 cData4 :=
  (.mul cData6387 cData6359)

def cData6389 : TypedTerm cData6308 cData4 :=
  (.snd cData6386)

def cData6390 : TypedTerm cData6308 cData4 :=
  (.mul cData6389 cData6362)

def cData6391 : TypedTerm cData6308 cData4 :=
  (.add cData6388 cData6390)

def cData6392 : TypedTerm cData6308 cData4 :=
  (.add cData6356 cData6391)

def cData6393 : TypedTerm cData6308 cData4 :=
  (.mul cData6392 cData6392)

def cData6394 : TypedTerm cData6308 cData4 :=
  (.mul cData6393 cData6392)

def cData6395 : TypedTerm cData6308 cData4 :=
  (.neg cData6391)

def cData6396 : TypedTerm cData6308 cData4 :=
  (.add cData6356 cData6395)

def cData6397 : TypedTerm cData6308 cData4 :=
  (.mul cData6396 cData6396)

def cData6398 : TypedTerm cData6308 cData4 :=
  (.mul cData6397 cData6396)

def cData6399 : TypedTerm cData6308 cData4 :=
  (.inv cData6398)

def cData6400 : TypedTerm cData6308 cData4 :=
  (.ite cData6355 cData6394 cData6399)

def cData6401 : TypedTerm cData6308 cData4 :=
  (.mul cData6310 cData6400)

def cData6402 : TypedTerm cData6306 cData4 :=
  (.sum cData6307 cData6401)

def cData6403 : TypedFormula cData6306 :=
  (.eq cData6375 cData6402)

def cData6404 : TypedFormula cData4251 :=
  (.all cData16 cData6403)

def cData6405 : List Ty :=
  [cData16, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6406 : TypedTerm cData6405 cData16 :=
  (.bound .zero)

def cData6407 : List Ty :=
  [cData15, cData16, cData5, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6408 : TypedTerm cData6407 cData15 :=
  (.bound .zero)

def cData6409 : TypedTerm cData6407 cData4 :=
  (.fst cData6408)

def cData6410 : TypedTerm cData6407 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6411 : TypedTerm cData6407 cData11 :=
  (.snd cData6410)

def cData6412 : TypedTerm cData6407 cData10 :=
  (.snd cData6411)

def cData6413 : TypedTerm cData6407 cData5 :=
  (.fst cData6412)

def cData6414 : TypedTerm cData6407 cData4 :=
  (.fst cData6413)

def cData6415 : TypedTerm cData6407 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6416 : TypedTerm cData6407 cData4 :=
  (.fst cData6415)

def cData6417 : TypedTerm cData6407 cData4 :=
  (.star cData6416)

def cData6418 : TypedTerm cData6407 cData4 :=
  (.mul cData6414 cData6417)

def cData6419 : TypedTerm cData6407 cData4 :=
  (.star cData6414)

def cData6420 : TypedTerm cData6407 cData4 :=
  (.mul cData6416 cData6419)

def cData6421 : TypedTerm cData6407 cData4 :=
  (.neg cData6420)

def cData6422 : TypedTerm cData6407 cData4 :=
  (.add cData6418 cData6421)

def cData6423 : TypedTerm cData6407 cData4 :=
  (.snd cData6413)

def cData6424 : TypedTerm cData6407 cData4 :=
  (.snd cData6415)

def cData6425 : TypedTerm cData6407 cData4 :=
  (.star cData6424)

def cData6426 : TypedTerm cData6407 cData4 :=
  (.mul cData6423 cData6425)

def cData6427 : TypedTerm cData6407 cData4 :=
  (.star cData6423)

def cData6428 : TypedTerm cData6407 cData4 :=
  (.mul cData6424 cData6427)

def cData6429 : TypedTerm cData6407 cData4 :=
  (.neg cData6428)

def cData6430 : TypedTerm cData6407 cData4 :=
  (.add cData6426 cData6429)

def cData6431 : TypedTerm cData6407 cData4 :=
  (.add cData6422 cData6430)

def cData6432 : TypedTerm cData6407 cData4 :=
  (.add cData6422 cData6431)

def cData6433 : TypedTerm cData6407 cData5 :=
  (.snd cData6408)

def cData6434 : TypedTerm cData6407 cData4 :=
  (.fst cData6433)

def cData6435 : TypedTerm cData6407 cData4 :=
  (.mul cData6432 cData6434)

def cData6436 : TypedTerm cData6407 cData4 :=
  (.mul cData6414 cData6425)

def cData6437 : TypedTerm cData6407 cData4 :=
  (.mul cData6416 cData6427)

def cData6438 : TypedTerm cData6407 cData4 :=
  (.neg cData6437)

def cData6439 : TypedTerm cData6407 cData4 :=
  (.add cData6436 cData6438)

def cData6440 : TypedTerm cData6407 cData4 :=
  (.snd cData6433)

def cData6441 : TypedTerm cData6407 cData4 :=
  (.mul cData6439 cData6440)

def cData6442 : TypedTerm cData6407 cData4 :=
  (.add cData6435 cData6441)

def cData6443 : TypedTerm cData6407 cData4 :=
  (.mul cData6423 cData6417)

def cData6444 : TypedTerm cData6407 cData4 :=
  (.mul cData6424 cData6419)

def cData6445 : TypedTerm cData6407 cData4 :=
  (.neg cData6444)

def cData6446 : TypedTerm cData6407 cData4 :=
  (.add cData6443 cData6445)

def cData6447 : TypedTerm cData6407 cData4 :=
  (.mul cData6446 cData6434)

def cData6448 : TypedTerm cData6407 cData4 :=
  (.add cData6430 cData6431)

def cData6449 : TypedTerm cData6407 cData4 :=
  (.mul cData6448 cData6440)

def cData6450 : TypedTerm cData6407 cData4 :=
  (.add cData6447 cData6449)

def cData6451 : TypedTerm cData6407 cData5 :=
  (.pair cData6442 cData6450)

def cData6452 : TypedTerm cData6407 cData15 :=
  (.pair cData6409 cData6451)

def cData6453 : TypedTerm cData6405 cData16 :=
  (.map cData6406 cData6452)

def cData6454 : TypedTerm cData6407 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6455 : TypedTerm cData6407 cData4 :=
  .one

def cData6456 : TypedTerm cData6407 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6457 : TypedTerm cData6407 cData4 :=
  (.fst cData6456)

def cData6458 : TypedTerm cData6407 cData4 :=
  (.star cData6434)

def cData6459 : TypedTerm cData6407 cData4 :=
  (.mul cData6457 cData6458)

def cData6460 : TypedTerm cData6407 cData4 :=
  (.snd cData6456)

def cData6461 : TypedTerm cData6407 cData4 :=
  (.star cData6440)

def cData6462 : TypedTerm cData6407 cData4 :=
  (.mul cData6460 cData6461)

def cData6463 : TypedTerm cData6407 cData4 :=
  (.add cData6459 cData6462)

def cData6464 : TypedTerm cData6407 cData4 :=
  (.add cData6455 cData6463)

def cData6465 : TypedTerm cData6407 cData4 :=
  (.mul cData6464 cData6464)

def cData6466 : TypedTerm cData6407 cData4 :=
  (.mul cData6465 cData6464)

def cData6467 : TypedTerm cData6407 cData4 :=
  (.neg cData6463)

def cData6468 : TypedTerm cData6407 cData4 :=
  (.add cData6455 cData6467)

def cData6469 : TypedTerm cData6407 cData4 :=
  (.mul cData6468 cData6468)

def cData6470 : TypedTerm cData6407 cData4 :=
  (.mul cData6469 cData6468)

def cData6471 : TypedTerm cData6407 cData4 :=
  (.inv cData6470)

def cData6472 : TypedTerm cData6407 cData4 :=
  (.ite cData6454 cData6466 cData6471)

def cData6473 : TypedTerm cData6407 cData4 :=
  (.mul cData6409 cData6472)

def cData6474 : TypedTerm cData6405 cData4 :=
  (.sum cData6453 cData6473)

def cData6475 : TypedTerm cData6407 cData4 :=
  (.star cData6432)

def cData6476 : TypedTerm cData6407 cData4 :=
  (.mul cData6475 cData6457)

def cData6477 : TypedTerm cData6407 cData4 :=
  (.star cData6446)

def cData6478 : TypedTerm cData6407 cData4 :=
  (.mul cData6477 cData6460)

def cData6479 : TypedTerm cData6407 cData4 :=
  (.add cData6476 cData6478)

def cData6480 : TypedTerm cData6407 cData4 :=
  (.star cData6439)

def cData6481 : TypedTerm cData6407 cData4 :=
  (.mul cData6480 cData6457)

def cData6482 : TypedTerm cData6407 cData4 :=
  (.star cData6448)

def cData6483 : TypedTerm cData6407 cData4 :=
  (.mul cData6482 cData6460)

def cData6484 : TypedTerm cData6407 cData4 :=
  (.add cData6481 cData6483)

def cData6485 : TypedTerm cData6407 cData5 :=
  (.pair cData6479 cData6484)

def cData6486 : TypedTerm cData6407 cData4 :=
  (.fst cData6485)

def cData6487 : TypedTerm cData6407 cData4 :=
  (.mul cData6486 cData6458)

def cData6488 : TypedTerm cData6407 cData4 :=
  (.snd cData6485)

def cData6489 : TypedTerm cData6407 cData4 :=
  (.mul cData6488 cData6461)

def cData6490 : TypedTerm cData6407 cData4 :=
  (.add cData6487 cData6489)

def cData6491 : TypedTerm cData6407 cData4 :=
  (.add cData6455 cData6490)

def cData6492 : TypedTerm cData6407 cData4 :=
  (.mul cData6491 cData6491)

def cData6493 : TypedTerm cData6407 cData4 :=
  (.mul cData6492 cData6491)

def cData6494 : TypedTerm cData6407 cData4 :=
  (.neg cData6490)

def cData6495 : TypedTerm cData6407 cData4 :=
  (.add cData6455 cData6494)

def cData6496 : TypedTerm cData6407 cData4 :=
  (.mul cData6495 cData6495)

def cData6497 : TypedTerm cData6407 cData4 :=
  (.mul cData6496 cData6495)

def cData6498 : TypedTerm cData6407 cData4 :=
  (.inv cData6497)

def cData6499 : TypedTerm cData6407 cData4 :=
  (.ite cData6454 cData6493 cData6498)

def cData6500 : TypedTerm cData6407 cData4 :=
  (.mul cData6409 cData6499)

def cData6501 : TypedTerm cData6405 cData4 :=
  (.sum cData6406 cData6500)

def cData6502 : TypedFormula cData6405 :=
  (.eq cData6474 cData6501)

def cData6503 : TypedFormula cData4345 :=
  (.all cData16 cData6502)

def cData6504 : TypedFormula cData4251 :=
  (.all cData5 cData6503)

def cData6505 : List Ty :=
  [cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6506 : List Ty :=
  [cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6507 : List Ty :=
  [cData16, cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6508 : TypedTerm cData6507 cData16 :=
  (.bound .zero)

def cData6509 : List Ty :=
  [cData15, cData16, cData5, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6510 : TypedTerm cData6509 cData15 :=
  (.bound .zero)

def cData6511 : TypedTerm cData6509 cData4 :=
  (.fst cData6510)

def cData6512 : TypedTerm cData6509 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6513 : TypedTerm cData6509 cData11 :=
  (.snd cData6512)

def cData6514 : TypedTerm cData6509 cData10 :=
  (.snd cData6513)

def cData6515 : TypedTerm cData6509 cData5 :=
  (.fst cData6514)

def cData6516 : TypedTerm cData6509 cData4 :=
  (.fst cData6515)

def cData6517 : TypedTerm cData6509 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6518 : TypedTerm cData6509 cData4 :=
  (.fst cData6517)

def cData6519 : TypedTerm cData6509 cData4 :=
  (.star cData6518)

def cData6520 : TypedTerm cData6509 cData4 :=
  (.mul cData6516 cData6519)

def cData6521 : TypedTerm cData6509 cData4 :=
  (.star cData6516)

def cData6522 : TypedTerm cData6509 cData4 :=
  (.mul cData6518 cData6521)

def cData6523 : TypedTerm cData6509 cData4 :=
  (.neg cData6522)

def cData6524 : TypedTerm cData6509 cData4 :=
  (.add cData6520 cData6523)

def cData6525 : TypedTerm cData6509 cData4 :=
  (.snd cData6515)

def cData6526 : TypedTerm cData6509 cData4 :=
  (.snd cData6517)

def cData6527 : TypedTerm cData6509 cData4 :=
  (.star cData6526)

def cData6528 : TypedTerm cData6509 cData4 :=
  (.mul cData6525 cData6527)

def cData6529 : TypedTerm cData6509 cData4 :=
  (.star cData6525)

def cData6530 : TypedTerm cData6509 cData4 :=
  (.mul cData6526 cData6529)

def cData6531 : TypedTerm cData6509 cData4 :=
  (.neg cData6530)

def cData6532 : TypedTerm cData6509 cData4 :=
  (.add cData6528 cData6531)

def cData6533 : TypedTerm cData6509 cData4 :=
  (.add cData6524 cData6532)

def cData6534 : TypedTerm cData6509 cData4 :=
  (.add cData6524 cData6533)

def cData6535 : TypedTerm cData6509 cData5 :=
  (.snd cData6510)

def cData6536 : TypedTerm cData6509 cData4 :=
  (.fst cData6535)

def cData6537 : TypedTerm cData6509 cData4 :=
  (.mul cData6534 cData6536)

def cData6538 : TypedTerm cData6509 cData4 :=
  (.mul cData6516 cData6527)

def cData6539 : TypedTerm cData6509 cData4 :=
  (.mul cData6518 cData6529)

def cData6540 : TypedTerm cData6509 cData4 :=
  (.neg cData6539)

def cData6541 : TypedTerm cData6509 cData4 :=
  (.add cData6538 cData6540)

def cData6542 : TypedTerm cData6509 cData4 :=
  (.snd cData6535)

def cData6543 : TypedTerm cData6509 cData4 :=
  (.mul cData6541 cData6542)

def cData6544 : TypedTerm cData6509 cData4 :=
  (.add cData6537 cData6543)

def cData6545 : TypedTerm cData6509 cData4 :=
  (.mul cData6525 cData6519)

def cData6546 : TypedTerm cData6509 cData4 :=
  (.mul cData6526 cData6521)

def cData6547 : TypedTerm cData6509 cData4 :=
  (.neg cData6546)

def cData6548 : TypedTerm cData6509 cData4 :=
  (.add cData6545 cData6547)

def cData6549 : TypedTerm cData6509 cData4 :=
  (.mul cData6548 cData6536)

def cData6550 : TypedTerm cData6509 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6551 : TypedTerm cData6509 cData4 :=
  (.mul cData6550 cData6542)

def cData6552 : TypedTerm cData6509 cData4 :=
  (.add cData6549 cData6551)

def cData6553 : TypedTerm cData6509 cData5 :=
  (.pair cData6544 cData6552)

def cData6554 : TypedTerm cData6509 cData15 :=
  (.pair cData6511 cData6553)

def cData6555 : TypedTerm cData6507 cData16 :=
  (.map cData6508 cData6554)

def cData6556 : TypedTerm cData6509 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData6557 : TypedTerm cData6509 cData4 :=
  .one

def cData6558 : TypedTerm cData6509 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6559 : TypedTerm cData6509 cData4 :=
  (.fst cData6558)

def cData6560 : TypedTerm cData6509 cData4 :=
  (.star cData6536)

def cData6561 : TypedTerm cData6509 cData4 :=
  (.mul cData6559 cData6560)

def cData6562 : TypedTerm cData6509 cData4 :=
  (.snd cData6558)

def cData6563 : TypedTerm cData6509 cData4 :=
  (.star cData6542)

def cData6564 : TypedTerm cData6509 cData4 :=
  (.mul cData6562 cData6563)

def cData6565 : TypedTerm cData6509 cData4 :=
  (.add cData6561 cData6564)

def cData6566 : TypedTerm cData6509 cData4 :=
  (.add cData6557 cData6565)

def cData6567 : TypedTerm cData6509 cData4 :=
  (.mul cData6566 cData6566)

def cData6568 : TypedTerm cData6509 cData4 :=
  (.mul cData6567 cData6566)

def cData6569 : TypedTerm cData6509 cData4 :=
  (.neg cData6565)

def cData6570 : TypedTerm cData6509 cData4 :=
  (.add cData6557 cData6569)

def cData6571 : TypedTerm cData6509 cData4 :=
  (.mul cData6570 cData6570)

def cData6572 : TypedTerm cData6509 cData4 :=
  (.mul cData6571 cData6570)

def cData6573 : TypedTerm cData6509 cData4 :=
  (.inv cData6572)

def cData6574 : TypedTerm cData6509 cData4 :=
  (.ite cData6556 cData6568 cData6573)

def cData6575 : TypedTerm cData6509 cData4 :=
  (.mul cData6511 cData6574)

def cData6576 : TypedTerm cData6507 cData4 :=
  (.sum cData6555 cData6575)

def cData6577 : TypedTerm cData6509 cData4 :=
  (.star cData6534)

def cData6578 : TypedTerm cData6509 cData4 :=
  (.mul cData6577 cData6559)

def cData6579 : TypedTerm cData6509 cData4 :=
  (.star cData6548)

def cData6580 : TypedTerm cData6509 cData4 :=
  (.mul cData6579 cData6562)

def cData6581 : TypedTerm cData6509 cData4 :=
  (.add cData6578 cData6580)

def cData6582 : TypedTerm cData6509 cData4 :=
  (.star cData6541)

def cData6583 : TypedTerm cData6509 cData4 :=
  (.mul cData6582 cData6559)

def cData6584 : TypedTerm cData6509 cData4 :=
  (.star cData6550)

def cData6585 : TypedTerm cData6509 cData4 :=
  (.mul cData6584 cData6562)

def cData6586 : TypedTerm cData6509 cData4 :=
  (.add cData6583 cData6585)

def cData6587 : TypedTerm cData6509 cData5 :=
  (.pair cData6581 cData6586)

def cData6588 : TypedTerm cData6509 cData4 :=
  (.fst cData6587)

def cData6589 : TypedTerm cData6509 cData4 :=
  (.mul cData6588 cData6560)

def cData6590 : TypedTerm cData6509 cData4 :=
  (.snd cData6587)

def cData6591 : TypedTerm cData6509 cData4 :=
  (.mul cData6590 cData6563)

def cData6592 : TypedTerm cData6509 cData4 :=
  (.add cData6589 cData6591)

def cData6593 : TypedTerm cData6509 cData4 :=
  (.add cData6557 cData6592)

def cData6594 : TypedTerm cData6509 cData4 :=
  (.mul cData6593 cData6593)

def cData6595 : TypedTerm cData6509 cData4 :=
  (.mul cData6594 cData6593)

def cData6596 : TypedTerm cData6509 cData4 :=
  (.neg cData6592)

def cData6597 : TypedTerm cData6509 cData4 :=
  (.add cData6557 cData6596)

def cData6598 : TypedTerm cData6509 cData4 :=
  (.mul cData6597 cData6597)

def cData6599 : TypedTerm cData6509 cData4 :=
  (.mul cData6598 cData6597)

def cData6600 : TypedTerm cData6509 cData4 :=
  (.inv cData6599)

def cData6601 : TypedTerm cData6509 cData4 :=
  (.ite cData6556 cData6595 cData6600)

def cData6602 : TypedTerm cData6509 cData4 :=
  (.mul cData6511 cData6601)

def cData6603 : TypedTerm cData6507 cData4 :=
  (.sum cData6508 cData6602)

def cData6604 : TypedFormula cData6507 :=
  (.eq cData6576 cData6603)

def cData6605 : TypedFormula cData6506 :=
  (.all cData16 cData6604)

def cData6606 : TypedFormula cData6505 :=
  (.all cData5 cData6605)

def cData6607 : TypedFormula cData4251 :=
  (.all cData4 cData6606)

def cData6608 : List Ty :=
  [cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6609 : List Ty :=
  [cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6610 : List Ty :=
  [cData16, cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6611 : TypedTerm cData6610 cData16 :=
  (.bound .zero)

def cData6612 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6613 : TypedTerm cData6612 cData15 :=
  (.bound .zero)

def cData6614 : TypedTerm cData6612 cData4 :=
  (.fst cData6613)

def cData6615 : TypedTerm cData6612 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData6616 : TypedTerm cData6612 cData11 :=
  (.snd cData6615)

def cData6617 : TypedTerm cData6612 cData10 :=
  (.snd cData6616)

def cData6618 : TypedTerm cData6612 cData5 :=
  (.fst cData6617)

def cData6619 : TypedTerm cData6612 cData4 :=
  (.fst cData6618)

def cData6620 : TypedTerm cData6612 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6621 : TypedTerm cData6612 cData4 :=
  (.fst cData6620)

def cData6622 : TypedTerm cData6612 cData4 :=
  (.star cData6621)

def cData6623 : TypedTerm cData6612 cData4 :=
  (.mul cData6619 cData6622)

def cData6624 : TypedTerm cData6612 cData4 :=
  (.star cData6619)

def cData6625 : TypedTerm cData6612 cData4 :=
  (.mul cData6621 cData6624)

def cData6626 : TypedTerm cData6612 cData4 :=
  (.neg cData6625)

def cData6627 : TypedTerm cData6612 cData4 :=
  (.add cData6623 cData6626)

def cData6628 : TypedTerm cData6612 cData4 :=
  (.snd cData6618)

def cData6629 : TypedTerm cData6612 cData4 :=
  (.snd cData6620)

def cData6630 : TypedTerm cData6612 cData4 :=
  (.star cData6629)

def cData6631 : TypedTerm cData6612 cData4 :=
  (.mul cData6628 cData6630)

def cData6632 : TypedTerm cData6612 cData4 :=
  (.star cData6628)

def cData6633 : TypedTerm cData6612 cData4 :=
  (.mul cData6629 cData6632)

def cData6634 : TypedTerm cData6612 cData4 :=
  (.neg cData6633)

def cData6635 : TypedTerm cData6612 cData4 :=
  (.add cData6631 cData6634)

def cData6636 : TypedTerm cData6612 cData4 :=
  (.add cData6627 cData6635)

def cData6637 : TypedTerm cData6612 cData4 :=
  (.add cData6627 cData6636)

def cData6638 : TypedTerm cData6612 cData5 :=
  (.snd cData6613)

def cData6639 : TypedTerm cData6612 cData4 :=
  (.fst cData6638)

def cData6640 : TypedTerm cData6612 cData4 :=
  (.mul cData6637 cData6639)

def cData6641 : TypedTerm cData6612 cData4 :=
  (.mul cData6619 cData6630)

def cData6642 : TypedTerm cData6612 cData4 :=
  (.mul cData6621 cData6632)

def cData6643 : TypedTerm cData6612 cData4 :=
  (.neg cData6642)

def cData6644 : TypedTerm cData6612 cData4 :=
  (.add cData6641 cData6643)

def cData6645 : TypedTerm cData6612 cData4 :=
  (.snd cData6638)

def cData6646 : TypedTerm cData6612 cData4 :=
  (.mul cData6644 cData6645)

def cData6647 : TypedTerm cData6612 cData4 :=
  (.add cData6640 cData6646)

def cData6648 : TypedTerm cData6612 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData6649 : TypedTerm cData6612 cData4 :=
  (.mul cData6648 cData6639)

def cData6650 : TypedTerm cData6612 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6651 : TypedTerm cData6612 cData4 :=
  (.mul cData6650 cData6645)

def cData6652 : TypedTerm cData6612 cData4 :=
  (.add cData6649 cData6651)

def cData6653 : TypedTerm cData6612 cData5 :=
  (.pair cData6647 cData6652)

def cData6654 : TypedTerm cData6612 cData15 :=
  (.pair cData6614 cData6653)

def cData6655 : TypedTerm cData6610 cData16 :=
  (.map cData6611 cData6654)

def cData6656 : TypedTerm cData6612 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData6657 : TypedTerm cData6612 cData4 :=
  .one

def cData6658 : TypedTerm cData6612 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6659 : TypedTerm cData6612 cData4 :=
  (.fst cData6658)

def cData6660 : TypedTerm cData6612 cData4 :=
  (.star cData6639)

def cData6661 : TypedTerm cData6612 cData4 :=
  (.mul cData6659 cData6660)

def cData6662 : TypedTerm cData6612 cData4 :=
  (.snd cData6658)

def cData6663 : TypedTerm cData6612 cData4 :=
  (.star cData6645)

def cData6664 : TypedTerm cData6612 cData4 :=
  (.mul cData6662 cData6663)

def cData6665 : TypedTerm cData6612 cData4 :=
  (.add cData6661 cData6664)

def cData6666 : TypedTerm cData6612 cData4 :=
  (.add cData6657 cData6665)

def cData6667 : TypedTerm cData6612 cData4 :=
  (.mul cData6666 cData6666)

def cData6668 : TypedTerm cData6612 cData4 :=
  (.mul cData6667 cData6666)

def cData6669 : TypedTerm cData6612 cData4 :=
  (.neg cData6665)

def cData6670 : TypedTerm cData6612 cData4 :=
  (.add cData6657 cData6669)

def cData6671 : TypedTerm cData6612 cData4 :=
  (.mul cData6670 cData6670)

def cData6672 : TypedTerm cData6612 cData4 :=
  (.mul cData6671 cData6670)

def cData6673 : TypedTerm cData6612 cData4 :=
  (.inv cData6672)

def cData6674 : TypedTerm cData6612 cData4 :=
  (.ite cData6656 cData6668 cData6673)

def cData6675 : TypedTerm cData6612 cData4 :=
  (.mul cData6614 cData6674)

def cData6676 : TypedTerm cData6610 cData4 :=
  (.sum cData6655 cData6675)

def cData6677 : TypedTerm cData6612 cData4 :=
  (.star cData6637)

def cData6678 : TypedTerm cData6612 cData4 :=
  (.mul cData6677 cData6659)

def cData6679 : TypedTerm cData6612 cData4 :=
  (.star cData6648)

def cData6680 : TypedTerm cData6612 cData4 :=
  (.mul cData6679 cData6662)

def cData6681 : TypedTerm cData6612 cData4 :=
  (.add cData6678 cData6680)

def cData6682 : TypedTerm cData6612 cData4 :=
  (.star cData6644)

def cData6683 : TypedTerm cData6612 cData4 :=
  (.mul cData6682 cData6659)

def cData6684 : TypedTerm cData6612 cData4 :=
  (.star cData6650)

def cData6685 : TypedTerm cData6612 cData4 :=
  (.mul cData6684 cData6662)

def cData6686 : TypedTerm cData6612 cData4 :=
  (.add cData6683 cData6685)

def cData6687 : TypedTerm cData6612 cData5 :=
  (.pair cData6681 cData6686)

def cData6688 : TypedTerm cData6612 cData4 :=
  (.fst cData6687)

def cData6689 : TypedTerm cData6612 cData4 :=
  (.mul cData6688 cData6660)

def cData6690 : TypedTerm cData6612 cData4 :=
  (.snd cData6687)

def cData6691 : TypedTerm cData6612 cData4 :=
  (.mul cData6690 cData6663)

def cData6692 : TypedTerm cData6612 cData4 :=
  (.add cData6689 cData6691)

def cData6693 : TypedTerm cData6612 cData4 :=
  (.add cData6657 cData6692)

def cData6694 : TypedTerm cData6612 cData4 :=
  (.mul cData6693 cData6693)

def cData6695 : TypedTerm cData6612 cData4 :=
  (.mul cData6694 cData6693)

def cData6696 : TypedTerm cData6612 cData4 :=
  (.neg cData6692)

def cData6697 : TypedTerm cData6612 cData4 :=
  (.add cData6657 cData6696)

def cData6698 : TypedTerm cData6612 cData4 :=
  (.mul cData6697 cData6697)

def cData6699 : TypedTerm cData6612 cData4 :=
  (.mul cData6698 cData6697)

def cData6700 : TypedTerm cData6612 cData4 :=
  (.inv cData6699)

def cData6701 : TypedTerm cData6612 cData4 :=
  (.ite cData6656 cData6695 cData6700)

def cData6702 : TypedTerm cData6612 cData4 :=
  (.mul cData6614 cData6701)

def cData6703 : TypedTerm cData6610 cData4 :=
  (.sum cData6611 cData6702)

def cData6704 : TypedFormula cData6610 :=
  (.eq cData6676 cData6703)

def cData6705 : TypedFormula cData6609 :=
  (.all cData16 cData6704)

def cData6706 : TypedFormula cData6608 :=
  (.all cData5 cData6705)

def cData6707 : TypedFormula cData6505 :=
  (.all cData4 cData6706)

def cData6708 : TypedFormula cData4251 :=
  (.all cData4 cData6707)

def cData6709 : List Ty :=
  [cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6710 : List Ty :=
  [cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6711 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6712 : TypedTerm cData6711 cData16 :=
  (.bound .zero)

def cData6713 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6714 : TypedTerm cData6713 cData15 :=
  (.bound .zero)

def cData6715 : TypedTerm cData6713 cData4 :=
  (.fst cData6714)

def cData6716 : TypedTerm cData6713 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData6717 : TypedTerm cData6713 cData11 :=
  (.snd cData6716)

def cData6718 : TypedTerm cData6713 cData10 :=
  (.snd cData6717)

def cData6719 : TypedTerm cData6713 cData5 :=
  (.fst cData6718)

def cData6720 : TypedTerm cData6713 cData4 :=
  (.fst cData6719)

def cData6721 : TypedTerm cData6713 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData6722 : TypedTerm cData6713 cData4 :=
  (.fst cData6721)

def cData6723 : TypedTerm cData6713 cData4 :=
  (.star cData6722)

def cData6724 : TypedTerm cData6713 cData4 :=
  (.mul cData6720 cData6723)

def cData6725 : TypedTerm cData6713 cData4 :=
  (.star cData6720)

def cData6726 : TypedTerm cData6713 cData4 :=
  (.mul cData6722 cData6725)

def cData6727 : TypedTerm cData6713 cData4 :=
  (.neg cData6726)

def cData6728 : TypedTerm cData6713 cData4 :=
  (.add cData6724 cData6727)

def cData6729 : TypedTerm cData6713 cData4 :=
  (.snd cData6719)

def cData6730 : TypedTerm cData6713 cData4 :=
  (.snd cData6721)

def cData6731 : TypedTerm cData6713 cData4 :=
  (.star cData6730)

def cData6732 : TypedTerm cData6713 cData4 :=
  (.mul cData6729 cData6731)

def cData6733 : TypedTerm cData6713 cData4 :=
  (.star cData6729)

def cData6734 : TypedTerm cData6713 cData4 :=
  (.mul cData6730 cData6733)

def cData6735 : TypedTerm cData6713 cData4 :=
  (.neg cData6734)

def cData6736 : TypedTerm cData6713 cData4 :=
  (.add cData6732 cData6735)

def cData6737 : TypedTerm cData6713 cData4 :=
  (.add cData6728 cData6736)

def cData6738 : TypedTerm cData6713 cData4 :=
  (.add cData6728 cData6737)

def cData6739 : TypedTerm cData6713 cData5 :=
  (.snd cData6714)

def cData6740 : TypedTerm cData6713 cData4 :=
  (.fst cData6739)

def cData6741 : TypedTerm cData6713 cData4 :=
  (.mul cData6738 cData6740)

def cData6742 : TypedTerm cData6713 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6743 : TypedTerm cData6713 cData4 :=
  (.snd cData6739)

def cData6744 : TypedTerm cData6713 cData4 :=
  (.mul cData6742 cData6743)

def cData6745 : TypedTerm cData6713 cData4 :=
  (.add cData6741 cData6744)

def cData6746 : TypedTerm cData6713 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData6747 : TypedTerm cData6713 cData4 :=
  (.mul cData6746 cData6740)

def cData6748 : TypedTerm cData6713 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6749 : TypedTerm cData6713 cData4 :=
  (.mul cData6748 cData6743)

def cData6750 : TypedTerm cData6713 cData4 :=
  (.add cData6747 cData6749)

def cData6751 : TypedTerm cData6713 cData5 :=
  (.pair cData6745 cData6750)

def cData6752 : TypedTerm cData6713 cData15 :=
  (.pair cData6715 cData6751)

def cData6753 : TypedTerm cData6711 cData16 :=
  (.map cData6712 cData6752)

def cData6754 : TypedTerm cData6713 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData6755 : TypedTerm cData6713 cData4 :=
  .one

def cData6756 : TypedTerm cData6713 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6757 : TypedTerm cData6713 cData4 :=
  (.fst cData6756)

def cData6758 : TypedTerm cData6713 cData4 :=
  (.star cData6740)

def cData6759 : TypedTerm cData6713 cData4 :=
  (.mul cData6757 cData6758)

def cData6760 : TypedTerm cData6713 cData4 :=
  (.snd cData6756)

def cData6761 : TypedTerm cData6713 cData4 :=
  (.star cData6743)

def cData6762 : TypedTerm cData6713 cData4 :=
  (.mul cData6760 cData6761)

def cData6763 : TypedTerm cData6713 cData4 :=
  (.add cData6759 cData6762)

def cData6764 : TypedTerm cData6713 cData4 :=
  (.add cData6755 cData6763)

def cData6765 : TypedTerm cData6713 cData4 :=
  (.mul cData6764 cData6764)

def cData6766 : TypedTerm cData6713 cData4 :=
  (.mul cData6765 cData6764)

def cData6767 : TypedTerm cData6713 cData4 :=
  (.neg cData6763)

def cData6768 : TypedTerm cData6713 cData4 :=
  (.add cData6755 cData6767)

def cData6769 : TypedTerm cData6713 cData4 :=
  (.mul cData6768 cData6768)

def cData6770 : TypedTerm cData6713 cData4 :=
  (.mul cData6769 cData6768)

def cData6771 : TypedTerm cData6713 cData4 :=
  (.inv cData6770)

def cData6772 : TypedTerm cData6713 cData4 :=
  (.ite cData6754 cData6766 cData6771)

def cData6773 : TypedTerm cData6713 cData4 :=
  (.mul cData6715 cData6772)

def cData6774 : TypedTerm cData6711 cData4 :=
  (.sum cData6753 cData6773)

def cData6775 : TypedTerm cData6713 cData4 :=
  (.star cData6738)

def cData6776 : TypedTerm cData6713 cData4 :=
  (.mul cData6775 cData6757)

def cData6777 : TypedTerm cData6713 cData4 :=
  (.star cData6746)

def cData6778 : TypedTerm cData6713 cData4 :=
  (.mul cData6777 cData6760)

def cData6779 : TypedTerm cData6713 cData4 :=
  (.add cData6776 cData6778)

def cData6780 : TypedTerm cData6713 cData4 :=
  (.star cData6742)

def cData6781 : TypedTerm cData6713 cData4 :=
  (.mul cData6780 cData6757)

def cData6782 : TypedTerm cData6713 cData4 :=
  (.star cData6748)

def cData6783 : TypedTerm cData6713 cData4 :=
  (.mul cData6782 cData6760)

def cData6784 : TypedTerm cData6713 cData4 :=
  (.add cData6781 cData6783)

def cData6785 : TypedTerm cData6713 cData5 :=
  (.pair cData6779 cData6784)

def cData6786 : TypedTerm cData6713 cData4 :=
  (.fst cData6785)

def cData6787 : TypedTerm cData6713 cData4 :=
  (.mul cData6786 cData6758)

def cData6788 : TypedTerm cData6713 cData4 :=
  (.snd cData6785)

def cData6789 : TypedTerm cData6713 cData4 :=
  (.mul cData6788 cData6761)

def cData6790 : TypedTerm cData6713 cData4 :=
  (.add cData6787 cData6789)

def cData6791 : TypedTerm cData6713 cData4 :=
  (.add cData6755 cData6790)

def cData6792 : TypedTerm cData6713 cData4 :=
  (.mul cData6791 cData6791)

def cData6793 : TypedTerm cData6713 cData4 :=
  (.mul cData6792 cData6791)

def cData6794 : TypedTerm cData6713 cData4 :=
  (.neg cData6790)

def cData6795 : TypedTerm cData6713 cData4 :=
  (.add cData6755 cData6794)

def cData6796 : TypedTerm cData6713 cData4 :=
  (.mul cData6795 cData6795)

def cData6797 : TypedTerm cData6713 cData4 :=
  (.mul cData6796 cData6795)

def cData6798 : TypedTerm cData6713 cData4 :=
  (.inv cData6797)

def cData6799 : TypedTerm cData6713 cData4 :=
  (.ite cData6754 cData6793 cData6798)

def cData6800 : TypedTerm cData6713 cData4 :=
  (.mul cData6715 cData6799)

def cData6801 : TypedTerm cData6711 cData4 :=
  (.sum cData6712 cData6800)

def cData6802 : TypedFormula cData6711 :=
  (.eq cData6774 cData6801)

def cData6803 : TypedFormula cData6710 :=
  (.all cData16 cData6802)

def cData6804 : TypedFormula cData6709 :=
  (.all cData5 cData6803)

def cData6805 : TypedFormula cData6608 :=
  (.all cData4 cData6804)

def cData6806 : TypedFormula cData6505 :=
  (.all cData4 cData6805)

def cData6807 : TypedFormula cData4251 :=
  (.all cData4 cData6806)

def cData6808 : List Ty :=
  [cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6809 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6810 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6811 : TypedTerm cData6810 cData16 :=
  (.bound .zero)

def cData6812 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6813 : TypedTerm cData6812 cData15 :=
  (.bound .zero)

def cData6814 : TypedTerm cData6812 cData4 :=
  (.fst cData6813)

def cData6815 : TypedTerm cData6812 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6816 : TypedTerm cData6812 cData5 :=
  (.snd cData6813)

def cData6817 : TypedTerm cData6812 cData4 :=
  (.fst cData6816)

def cData6818 : TypedTerm cData6812 cData4 :=
  (.mul cData6815 cData6817)

def cData6819 : TypedTerm cData6812 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6820 : TypedTerm cData6812 cData4 :=
  (.snd cData6816)

def cData6821 : TypedTerm cData6812 cData4 :=
  (.mul cData6819 cData6820)

def cData6822 : TypedTerm cData6812 cData4 :=
  (.add cData6818 cData6821)

def cData6823 : TypedTerm cData6812 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData6824 : TypedTerm cData6812 cData4 :=
  (.mul cData6823 cData6817)

def cData6825 : TypedTerm cData6812 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6826 : TypedTerm cData6812 cData4 :=
  (.mul cData6825 cData6820)

def cData6827 : TypedTerm cData6812 cData4 :=
  (.add cData6824 cData6826)

def cData6828 : TypedTerm cData6812 cData5 :=
  (.pair cData6822 cData6827)

def cData6829 : TypedTerm cData6812 cData15 :=
  (.pair cData6814 cData6828)

def cData6830 : TypedTerm cData6810 cData16 :=
  (.map cData6811 cData6829)

def cData6831 : TypedTerm cData6812 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData6832 : TypedTerm cData6812 cData4 :=
  .one

def cData6833 : TypedTerm cData6812 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6834 : TypedTerm cData6812 cData4 :=
  (.fst cData6833)

def cData6835 : TypedTerm cData6812 cData4 :=
  (.star cData6817)

def cData6836 : TypedTerm cData6812 cData4 :=
  (.mul cData6834 cData6835)

def cData6837 : TypedTerm cData6812 cData4 :=
  (.snd cData6833)

def cData6838 : TypedTerm cData6812 cData4 :=
  (.star cData6820)

def cData6839 : TypedTerm cData6812 cData4 :=
  (.mul cData6837 cData6838)

def cData6840 : TypedTerm cData6812 cData4 :=
  (.add cData6836 cData6839)

def cData6841 : TypedTerm cData6812 cData4 :=
  (.add cData6832 cData6840)

def cData6842 : TypedTerm cData6812 cData4 :=
  (.mul cData6841 cData6841)

def cData6843 : TypedTerm cData6812 cData4 :=
  (.mul cData6842 cData6841)

def cData6844 : TypedTerm cData6812 cData4 :=
  (.neg cData6840)

def cData6845 : TypedTerm cData6812 cData4 :=
  (.add cData6832 cData6844)

def cData6846 : TypedTerm cData6812 cData4 :=
  (.mul cData6845 cData6845)

def cData6847 : TypedTerm cData6812 cData4 :=
  (.mul cData6846 cData6845)

def cData6848 : TypedTerm cData6812 cData4 :=
  (.inv cData6847)

def cData6849 : TypedTerm cData6812 cData4 :=
  (.ite cData6831 cData6843 cData6848)

def cData6850 : TypedTerm cData6812 cData4 :=
  (.mul cData6814 cData6849)

def cData6851 : TypedTerm cData6810 cData4 :=
  (.sum cData6830 cData6850)

def cData6852 : TypedTerm cData6812 cData4 :=
  (.star cData6815)

def cData6853 : TypedTerm cData6812 cData4 :=
  (.mul cData6852 cData6834)

def cData6854 : TypedTerm cData6812 cData4 :=
  (.star cData6823)

def cData6855 : TypedTerm cData6812 cData4 :=
  (.mul cData6854 cData6837)

def cData6856 : TypedTerm cData6812 cData4 :=
  (.add cData6853 cData6855)

def cData6857 : TypedTerm cData6812 cData4 :=
  (.star cData6819)

def cData6858 : TypedTerm cData6812 cData4 :=
  (.mul cData6857 cData6834)

def cData6859 : TypedTerm cData6812 cData4 :=
  (.star cData6825)

def cData6860 : TypedTerm cData6812 cData4 :=
  (.mul cData6859 cData6837)

def cData6861 : TypedTerm cData6812 cData4 :=
  (.add cData6858 cData6860)

def cData6862 : TypedTerm cData6812 cData5 :=
  (.pair cData6856 cData6861)

def cData6863 : TypedTerm cData6812 cData4 :=
  (.fst cData6862)

def cData6864 : TypedTerm cData6812 cData4 :=
  (.mul cData6863 cData6835)

def cData6865 : TypedTerm cData6812 cData4 :=
  (.snd cData6862)

def cData6866 : TypedTerm cData6812 cData4 :=
  (.mul cData6865 cData6838)

def cData6867 : TypedTerm cData6812 cData4 :=
  (.add cData6864 cData6866)

def cData6868 : TypedTerm cData6812 cData4 :=
  (.add cData6832 cData6867)

def cData6869 : TypedTerm cData6812 cData4 :=
  (.mul cData6868 cData6868)

def cData6870 : TypedTerm cData6812 cData4 :=
  (.mul cData6869 cData6868)

def cData6871 : TypedTerm cData6812 cData4 :=
  (.neg cData6867)

def cData6872 : TypedTerm cData6812 cData4 :=
  (.add cData6832 cData6871)

def cData6873 : TypedTerm cData6812 cData4 :=
  (.mul cData6872 cData6872)

def cData6874 : TypedTerm cData6812 cData4 :=
  (.mul cData6873 cData6872)

def cData6875 : TypedTerm cData6812 cData4 :=
  (.inv cData6874)

def cData6876 : TypedTerm cData6812 cData4 :=
  (.ite cData6831 cData6870 cData6875)

def cData6877 : TypedTerm cData6812 cData4 :=
  (.mul cData6814 cData6876)

def cData6878 : TypedTerm cData6810 cData4 :=
  (.sum cData6811 cData6877)

def cData6879 : TypedFormula cData6810 :=
  (.eq cData6851 cData6878)

def cData6880 : TypedFormula cData6809 :=
  (.all cData16 cData6879)

def cData6881 : TypedFormula cData6808 :=
  (.all cData5 cData6880)

def cData6882 : TypedFormula cData6709 :=
  (.all cData4 cData6881)

def cData6883 : TypedFormula cData6608 :=
  (.all cData4 cData6882)

def cData6884 : TypedFormula cData6505 :=
  (.all cData4 cData6883)

def cData6885 : TypedFormula cData4251 :=
  (.all cData4 cData6884)

def cData6886 : List Ty :=
  [cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6887 : List Ty :=
  [cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6888 : List Ty :=
  [cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6889 : List Ty :=
  [cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6890 : List Ty :=
  [cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6891 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6892 : List Ty :=
  [cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6893 : TypedTerm cData6892 cData16 :=
  (.bound .zero)

def cData6894 : List Ty :=
  [cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6895 : TypedTerm cData6894 cData15 :=
  (.bound .zero)

def cData6896 : TypedTerm cData6894 cData4 :=
  (.fst cData6895)

def cData6897 : TypedTerm cData6894 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData6898 : TypedTerm cData6894 cData5 :=
  (.snd cData6895)

def cData6899 : TypedTerm cData6894 cData4 :=
  (.fst cData6898)

def cData6900 : TypedTerm cData6894 cData4 :=
  (.mul cData6897 cData6899)

def cData6901 : TypedTerm cData6894 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6902 : TypedTerm cData6894 cData4 :=
  (.snd cData6898)

def cData6903 : TypedTerm cData6894 cData4 :=
  (.mul cData6901 cData6902)

def cData6904 : TypedTerm cData6894 cData4 :=
  (.add cData6900 cData6903)

def cData6905 : TypedTerm cData6894 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData6906 : TypedTerm cData6894 cData4 :=
  (.mul cData6905 cData6899)

def cData6907 : TypedTerm cData6894 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6908 : TypedTerm cData6894 cData4 :=
  (.mul cData6907 cData6902)

def cData6909 : TypedTerm cData6894 cData4 :=
  (.add cData6906 cData6908)

def cData6910 : TypedTerm cData6894 cData5 :=
  (.pair cData6904 cData6909)

def cData6911 : TypedTerm cData6894 cData15 :=
  (.pair cData6896 cData6910)

def cData6912 : TypedTerm cData6892 cData16 :=
  (.map cData6893 cData6911)

def cData6913 : TypedTerm cData6894 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData6914 : TypedTerm cData6894 cData4 :=
  .one

def cData6915 : TypedTerm cData6894 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData6916 : TypedTerm cData6894 cData4 :=
  (.fst cData6915)

def cData6917 : TypedTerm cData6894 cData4 :=
  (.star cData6899)

def cData6918 : TypedTerm cData6894 cData4 :=
  (.mul cData6916 cData6917)

def cData6919 : TypedTerm cData6894 cData4 :=
  (.snd cData6915)

def cData6920 : TypedTerm cData6894 cData4 :=
  (.star cData6902)

def cData6921 : TypedTerm cData6894 cData4 :=
  (.mul cData6919 cData6920)

def cData6922 : TypedTerm cData6894 cData4 :=
  (.add cData6918 cData6921)

def cData6923 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData6922)

def cData6924 : TypedTerm cData6894 cData4 :=
  (.mul cData6923 cData6923)

def cData6925 : TypedTerm cData6894 cData4 :=
  (.mul cData6924 cData6923)

def cData6926 : TypedTerm cData6894 cData4 :=
  (.neg cData6922)

def cData6927 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData6926)

def cData6928 : TypedTerm cData6894 cData4 :=
  (.mul cData6927 cData6927)

def cData6929 : TypedTerm cData6894 cData4 :=
  (.mul cData6928 cData6927)

def cData6930 : TypedTerm cData6894 cData4 :=
  (.inv cData6929)

def cData6931 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData6925 cData6930)

def cData6932 : TypedTerm cData6894 cData4 :=
  (.mul cData6896 cData6931)

def cData6933 : TypedTerm cData6892 cData4 :=
  (.sum cData6912 cData6932)

def cData6934 : TypedTerm cData6894 cData4 :=
  (.star cData6897)

def cData6935 : TypedTerm cData6894 cData4 :=
  (.mul cData6934 cData6916)

def cData6936 : TypedTerm cData6894 cData4 :=
  (.star cData6905)

def cData6937 : TypedTerm cData6894 cData4 :=
  (.mul cData6936 cData6919)

def cData6938 : TypedTerm cData6894 cData4 :=
  (.add cData6935 cData6937)

def cData6939 : TypedTerm cData6894 cData4 :=
  (.star cData6901)

def cData6940 : TypedTerm cData6894 cData4 :=
  (.mul cData6939 cData6916)

def cData6941 : TypedTerm cData6894 cData4 :=
  (.star cData6907)

def cData6942 : TypedTerm cData6894 cData4 :=
  (.mul cData6941 cData6919)

def cData6943 : TypedTerm cData6894 cData4 :=
  (.add cData6940 cData6942)

def cData6944 : TypedTerm cData6894 cData5 :=
  (.pair cData6938 cData6943)

def cData6945 : TypedTerm cData6894 cData4 :=
  (.fst cData6944)

def cData6946 : TypedTerm cData6894 cData4 :=
  (.mul cData6945 cData6917)

def cData6947 : TypedTerm cData6894 cData4 :=
  (.snd cData6944)

def cData6948 : TypedTerm cData6894 cData4 :=
  (.mul cData6947 cData6920)

def cData6949 : TypedTerm cData6894 cData4 :=
  (.add cData6946 cData6948)

def cData6950 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData6949)

def cData6951 : TypedTerm cData6894 cData4 :=
  (.mul cData6950 cData6950)

def cData6952 : TypedTerm cData6894 cData4 :=
  (.mul cData6951 cData6950)

def cData6953 : TypedTerm cData6894 cData4 :=
  (.neg cData6949)

def cData6954 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData6953)

def cData6955 : TypedTerm cData6894 cData4 :=
  (.mul cData6954 cData6954)

def cData6956 : TypedTerm cData6894 cData4 :=
  (.mul cData6955 cData6954)

def cData6957 : TypedTerm cData6894 cData4 :=
  (.inv cData6956)

def cData6958 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData6952 cData6957)

def cData6959 : TypedTerm cData6894 cData4 :=
  (.mul cData6896 cData6958)

def cData6960 : TypedTerm cData6892 cData4 :=
  (.sum cData6893 cData6959)

def cData6961 : TypedFormula cData6892 :=
  (.eq cData6933 cData6960)

def cData6962 : TypedFormula cData6891 :=
  (.all cData16 cData6961)

def cData6963 : TypedFormula cData6890 :=
  (.all cData5 cData6962)

def cData6964 : TypedFormula cData6889 :=
  (.all cData4 cData6963)

def cData6965 : TypedFormula cData6888 :=
  (.all cData4 cData6964)

def cData6966 : TypedFormula cData6887 :=
  (.all cData4 cData6965)

def cData6967 : TypedFormula cData6886 :=
  (.all cData4 cData6966)

def cData6968 : TypedFormula cData4251 :=
  (.all cData2 cData6967)

def cData6969 : TypedTerm cData6886 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData6970 : TypedTerm cData6886 cData11 :=
  (.snd cData6969)

def cData6971 : TypedTerm cData6886 cData10 :=
  (.snd cData6970)

def cData6972 : TypedTerm cData6886 cData9 :=
  (.snd cData6971)

def cData6973 : TypedTerm cData6886 cData8 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6974 : TypedTerm cData6886 cData6 :=
  (.app cData6972 cData6973)

def cData6975 : List Ty :=
  [cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6976 : TypedTerm cData6975 cData16 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData6977 : List Ty :=
  [cData15, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData6978 : TypedTerm cData6977 cData15 :=
  (.bound .zero)

def cData6979 : TypedTerm cData6977 cData4 :=
  (.fst cData6978)

def cData6980 : TypedTerm cData6977 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData6981 : TypedTerm cData6977 cData4 :=
  .one

def cData6982 : TypedTerm cData6977 cData5 :=
  (.bound (.succ .zero))

def cData6983 : TypedTerm cData6977 cData4 :=
  (.fst cData6982)

def cData6984 : TypedTerm cData6977 cData5 :=
  (.snd cData6978)

def cData6985 : TypedTerm cData6977 cData4 :=
  (.fst cData6984)

def cData6986 : TypedTerm cData6977 cData4 :=
  (.star cData6985)

def cData6987 : TypedTerm cData6977 cData4 :=
  (.mul cData6983 cData6986)

def cData6988 : TypedTerm cData6977 cData4 :=
  (.snd cData6982)

def cData6989 : TypedTerm cData6977 cData4 :=
  (.snd cData6984)

def cData6990 : TypedTerm cData6977 cData4 :=
  (.star cData6989)

def cData6991 : TypedTerm cData6977 cData4 :=
  (.mul cData6988 cData6990)

def cData6992 : TypedTerm cData6977 cData4 :=
  (.add cData6987 cData6991)

def cData6993 : TypedTerm cData6977 cData4 :=
  (.add cData6981 cData6992)

def cData6994 : TypedTerm cData6977 cData4 :=
  (.mul cData6993 cData6993)

def cData6995 : TypedTerm cData6977 cData4 :=
  (.mul cData6994 cData6993)

def cData6996 : TypedTerm cData6977 cData4 :=
  (.neg cData6992)

def cData6997 : TypedTerm cData6977 cData4 :=
  (.add cData6981 cData6996)

def cData6998 : TypedTerm cData6977 cData4 :=
  (.mul cData6997 cData6997)

def cData6999 : TypedTerm cData6977 cData4 :=
  (.mul cData6998 cData6997)

def cData7000 : TypedTerm cData6977 cData4 :=
  (.inv cData6999)

def cData7001 : TypedTerm cData6977 cData4 :=
  (.ite cData6980 cData6995 cData7000)

def cData7002 : TypedTerm cData6977 cData4 :=
  (.mul cData6979 cData7001)

def cData7003 : TypedTerm cData6975 cData4 :=
  (.sum cData6976 cData7002)

def cData7004 : TypedTerm cData6886 cData6 :=
  (.lam cData7003)

def cData7005 : TypedFormula cData6886 :=
  (.eq cData6974 cData7004)

def cData7006 : TypedTerm cData6886 cData5 :=
  (.fst cData6971)

def cData7007 : TypedTerm cData6886 cData4 :=
  (.fst cData7006)

def cData7008 : TypedTerm cData6886 cData4 :=
  (.star cData7007)

def cData7009 : TypedTerm cData6886 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData7010 : TypedTerm cData6886 cData4 :=
  (.fst cData7009)

def cData7011 : TypedTerm cData6886 cData4 :=
  (.mul cData7008 cData7010)

def cData7012 : TypedTerm cData6886 cData4 :=
  (.snd cData7006)

def cData7013 : TypedTerm cData6886 cData4 :=
  (.star cData7012)

def cData7014 : TypedTerm cData6886 cData4 :=
  (.snd cData7009)

def cData7015 : TypedTerm cData6886 cData4 :=
  (.mul cData7013 cData7014)

def cData7016 : TypedTerm cData6886 cData4 :=
  (.add cData7011 cData7015)

def cData7017 : TypedTerm cData6886 cData4 :=
  .zero

def cData7018 : TypedFormula cData6886 :=
  (.eq cData7016 cData7017)

def cData7019 : TypedTerm cData6886 cData4 :=
  (.mul cData7007 cData7014)

def cData7020 : TypedTerm cData6886 cData4 :=
  (.mul cData7012 cData7010)

def cData7021 : TypedTerm cData6886 cData4 :=
  (.neg cData7020)

def cData7022 : TypedTerm cData6886 cData4 :=
  (.add cData7019 cData7021)

def cData7023 : TypedTerm cData6886 cData4 :=
  (.fst cData6970)

def cData7024 : TypedFormula cData6886 :=
  (.eq cData7022 cData7023)

def cData7025 : TypedFormula cData6886 :=
  (.conj cData7018 cData7024)

def cData7026 : TypedTerm cData6886 cData7 :=
  (.fst cData6969)

def cData7027 : List Ty :=
  [cData5, cData5, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7028 : TypedTerm cData7027 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7029 : TypedTerm cData7027 cData4 :=
  .one

def cData7030 : TypedTerm cData7027 cData5 :=
  (.bound (.succ .zero))

def cData7031 : TypedTerm cData7027 cData4 :=
  (.fst cData7030)

def cData7032 : TypedTerm cData7027 cData5 :=
  (.bound .zero)

def cData7033 : TypedTerm cData7027 cData4 :=
  (.fst cData7032)

def cData7034 : TypedTerm cData7027 cData4 :=
  (.star cData7033)

def cData7035 : TypedTerm cData7027 cData4 :=
  (.mul cData7031 cData7034)

def cData7036 : TypedTerm cData7027 cData4 :=
  (.snd cData7030)

def cData7037 : TypedTerm cData7027 cData4 :=
  (.snd cData7032)

def cData7038 : TypedTerm cData7027 cData4 :=
  (.star cData7037)

def cData7039 : TypedTerm cData7027 cData4 :=
  (.mul cData7036 cData7038)

def cData7040 : TypedTerm cData7027 cData4 :=
  (.add cData7035 cData7039)

def cData7041 : TypedTerm cData7027 cData4 :=
  (.add cData7029 cData7040)

def cData7042 : TypedTerm cData7027 cData4 :=
  (.mul cData7041 cData7041)

def cData7043 : TypedTerm cData7027 cData4 :=
  (.mul cData7042 cData7041)

def cData7044 : TypedTerm cData7027 cData4 :=
  (.neg cData7040)

def cData7045 : TypedTerm cData7027 cData4 :=
  (.add cData7029 cData7044)

def cData7046 : TypedTerm cData7027 cData4 :=
  (.mul cData7045 cData7045)

def cData7047 : TypedTerm cData7027 cData4 :=
  (.mul cData7046 cData7045)

def cData7048 : TypedTerm cData7027 cData4 :=
  (.inv cData7047)

def cData7049 : TypedTerm cData7027 cData4 :=
  (.ite cData7028 cData7043 cData7048)

def cData7050 : TypedTerm cData6975 cData6 :=
  (.lam cData7049)

def cData7051 : TypedTerm cData6886 cData7 :=
  (.lam cData7050)

def cData7052 : TypedFormula cData6886 :=
  (.eq cData7026 cData7051)

def cData7053 : TypedTerm cData6886 cData4 :=
  (.star cData7023)

def cData7054 : TypedTerm cData6886 cData4 :=
  (.mul cData7053 cData7023)

def cData7055 : TypedTerm cData6886 cData4 :=
  .one

def cData7056 : TypedFormula cData6886 :=
  (.eq cData7054 cData7055)

def cData7057 : TypedTerm cData6886 cData4 :=
  (.mul cData7008 cData7007)

def cData7058 : TypedTerm cData6886 cData4 :=
  (.mul cData7013 cData7012)

def cData7059 : TypedTerm cData6886 cData4 :=
  (.add cData7057 cData7058)

def cData7060 : TypedFormula cData6886 :=
  (.eq cData7059 cData7055)

def cData7061 : TypedFormula cData6886 :=
  (.conj cData7056 cData7060)

def cData7062 : TypedFormula cData6886 :=
  (.conj cData7052 cData7061)

def cData7063 : List Ty :=
  [cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7064 : List Ty :=
  [cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7065 : TypedTerm cData7064 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7066 : TypedTerm cData7064 cData11 :=
  (.snd cData7065)

def cData7067 : TypedTerm cData7064 cData10 :=
  (.snd cData7066)

def cData7068 : TypedTerm cData7064 cData9 :=
  (.snd cData7067)

def cData7069 : TypedTerm cData7064 cData8 :=
  (.bound (.succ .zero))

def cData7070 : TypedTerm cData7064 cData6 :=
  (.app cData7068 cData7069)

def cData7071 : List Ty :=
  [cData5, cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7072 : TypedTerm cData7071 cData16 :=
  (.bound (.succ .zero))

def cData7073 : List Ty :=
  [cData15, cData5, cData16, cData8, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7074 : TypedTerm cData7073 cData15 :=
  (.bound .zero)

def cData7075 : TypedTerm cData7073 cData4 :=
  (.fst cData7074)

def cData7076 : TypedTerm cData7073 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7077 : TypedTerm cData7073 cData4 :=
  .one

def cData7078 : TypedTerm cData7073 cData5 :=
  (.bound (.succ .zero))

def cData7079 : TypedTerm cData7073 cData4 :=
  (.fst cData7078)

def cData7080 : TypedTerm cData7073 cData5 :=
  (.snd cData7074)

def cData7081 : TypedTerm cData7073 cData4 :=
  (.fst cData7080)

def cData7082 : TypedTerm cData7073 cData4 :=
  (.star cData7081)

def cData7083 : TypedTerm cData7073 cData4 :=
  (.mul cData7079 cData7082)

def cData7084 : TypedTerm cData7073 cData4 :=
  (.snd cData7078)

def cData7085 : TypedTerm cData7073 cData4 :=
  (.snd cData7080)

def cData7086 : TypedTerm cData7073 cData4 :=
  (.star cData7085)

def cData7087 : TypedTerm cData7073 cData4 :=
  (.mul cData7084 cData7086)

def cData7088 : TypedTerm cData7073 cData4 :=
  (.add cData7083 cData7087)

def cData7089 : TypedTerm cData7073 cData4 :=
  (.add cData7077 cData7088)

def cData7090 : TypedTerm cData7073 cData4 :=
  (.mul cData7089 cData7089)

def cData7091 : TypedTerm cData7073 cData4 :=
  (.mul cData7090 cData7089)

def cData7092 : TypedTerm cData7073 cData4 :=
  (.neg cData7088)

def cData7093 : TypedTerm cData7073 cData4 :=
  (.add cData7077 cData7092)

def cData7094 : TypedTerm cData7073 cData4 :=
  (.mul cData7093 cData7093)

def cData7095 : TypedTerm cData7073 cData4 :=
  (.mul cData7094 cData7093)

def cData7096 : TypedTerm cData7073 cData4 :=
  (.inv cData7095)

def cData7097 : TypedTerm cData7073 cData4 :=
  (.ite cData7076 cData7091 cData7096)

def cData7098 : TypedTerm cData7073 cData4 :=
  (.mul cData7075 cData7097)

def cData7099 : TypedTerm cData7071 cData4 :=
  (.sum cData7072 cData7098)

def cData7100 : TypedTerm cData7064 cData6 :=
  (.lam cData7099)

def cData7101 : TypedFormula cData7064 :=
  (.eq cData7070 cData7100)

def cData7102 : TypedFormula cData7063 :=
  (.ex cData16 cData7101)

def cData7103 : TypedFormula cData6886 :=
  (.all cData8 cData7102)

def cData7104 : TypedTerm cData6886 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7105 : TypedTerm cData6886 cData11 :=
  (.snd cData7104)

def cData7106 : TypedTerm cData6886 cData10 :=
  (.snd cData7105)

def cData7107 : TypedTerm cData6886 cData5 :=
  (.fst cData7106)

def cData7108 : TypedTerm cData6886 cData4 :=
  (.fst cData7107)

def cData7109 : TypedTerm cData6886 cData4 :=
  (.star cData7108)

def cData7110 : TypedTerm cData6886 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7111 : TypedTerm cData6886 cData4 :=
  (.fst cData7110)

def cData7112 : TypedTerm cData6886 cData4 :=
  (.mul cData7109 cData7111)

def cData7113 : TypedTerm cData6886 cData4 :=
  (.snd cData7107)

def cData7114 : TypedTerm cData6886 cData4 :=
  (.star cData7113)

def cData7115 : TypedTerm cData6886 cData4 :=
  (.snd cData7110)

def cData7116 : TypedTerm cData6886 cData4 :=
  (.mul cData7114 cData7115)

def cData7117 : TypedTerm cData6886 cData4 :=
  (.add cData7112 cData7116)

def cData7118 : TypedFormula cData6886 :=
  (.eq cData7117 cData7017)

def cData7119 : TypedTerm cData6886 cData4 :=
  (.mul cData7108 cData7115)

def cData7120 : TypedTerm cData6886 cData4 :=
  (.mul cData7113 cData7111)

def cData7121 : TypedTerm cData6886 cData4 :=
  (.neg cData7120)

def cData7122 : TypedTerm cData6886 cData4 :=
  (.add cData7119 cData7121)

def cData7123 : TypedTerm cData6886 cData4 :=
  (.fst cData7105)

def cData7124 : TypedFormula cData6886 :=
  (.eq cData7122 cData7123)

def cData7125 : TypedFormula cData6886 :=
  (.conj cData7118 cData7124)

def cData7126 : TypedTerm cData6975 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7127 : TypedTerm cData6975 cData11 :=
  (.snd cData7126)

def cData7128 : TypedTerm cData6975 cData10 :=
  (.snd cData7127)

def cData7129 : TypedTerm cData6975 cData5 :=
  (.fst cData7128)

def cData7130 : TypedTerm cData6975 cData4 :=
  (.fst cData7129)

def cData7131 : TypedTerm cData6975 cData4 :=
  (.star cData7130)

def cData7132 : TypedTerm cData6975 cData5 :=
  (.bound .zero)

def cData7133 : TypedTerm cData6975 cData4 :=
  (.fst cData7132)

def cData7134 : TypedTerm cData6975 cData4 :=
  (.mul cData7131 cData7133)

def cData7135 : TypedTerm cData6975 cData4 :=
  (.snd cData7129)

def cData7136 : TypedTerm cData6975 cData4 :=
  (.star cData7135)

def cData7137 : TypedTerm cData6975 cData4 :=
  (.snd cData7132)

def cData7138 : TypedTerm cData6975 cData4 :=
  (.mul cData7136 cData7137)

def cData7139 : TypedTerm cData6975 cData4 :=
  (.add cData7134 cData7138)

def cData7140 : TypedTerm cData6975 cData4 :=
  .zero

def cData7141 : TypedFormula cData6975 :=
  (.eq cData7139 cData7140)

def cData7142 : TypedTerm cData6975 cData4 :=
  (.mul cData7130 cData7137)

def cData7143 : TypedTerm cData6975 cData4 :=
  (.mul cData7135 cData7133)

def cData7144 : TypedTerm cData6975 cData4 :=
  (.neg cData7143)

def cData7145 : TypedTerm cData6975 cData4 :=
  (.add cData7142 cData7144)

def cData7146 : TypedTerm cData6975 cData4 :=
  (.fst cData7127)

def cData7147 : TypedFormula cData6975 :=
  (.eq cData7145 cData7146)

def cData7148 : TypedFormula cData6975 :=
  (.conj cData7141 cData7147)

def cData7149 : TypedTerm cData6975 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7150 : TypedFormula cData6975 :=
  (.eq cData7132 cData7149)

def cData7151 : TypedFormula cData6975 :=
  (.imp cData7148 cData7150)

def cData7152 : TypedFormula cData6886 :=
  (.all cData5 cData7151)

def cData7153 : TypedFormula cData6886 :=
  (.conj cData7125 cData7152)

def cData7154 : TypedTerm cData7064 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7155 : TypedTerm cData7064 cData11 :=
  (.snd cData7154)

def cData7156 : TypedTerm cData7064 cData10 :=
  (.snd cData7155)

def cData7157 : TypedTerm cData7064 cData9 :=
  (.snd cData7156)

def cData7158 : TypedTerm cData7064 cData6 :=
  (.app cData7157 cData7069)

def cData7159 : TypedTerm cData7073 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData7160 : TypedTerm cData7073 cData4 :=
  (.ite cData7159 cData7091 cData7096)

def cData7161 : TypedTerm cData7073 cData4 :=
  (.mul cData7075 cData7160)

def cData7162 : TypedTerm cData7071 cData4 :=
  (.sum cData7072 cData7161)

def cData7163 : TypedTerm cData7064 cData6 :=
  (.lam cData7162)

def cData7164 : TypedFormula cData7064 :=
  (.eq cData7158 cData7163)

def cData7165 : TypedFormula cData7063 :=
  (.ex cData16 cData7164)

def cData7166 : TypedFormula cData6886 :=
  (.all cData8 cData7165)

def cData7167 : TypedTerm cData6886 cData7 :=
  (.fst cData7104)

def cData7168 : TypedTerm cData7027 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7169 : TypedTerm cData7027 cData4 :=
  (.ite cData7168 cData7043 cData7048)

def cData7170 : TypedTerm cData6975 cData6 :=
  (.lam cData7169)

def cData7171 : TypedTerm cData6886 cData7 :=
  (.lam cData7170)

def cData7172 : TypedFormula cData6886 :=
  (.eq cData7167 cData7171)

def cData7173 : TypedTerm cData6886 cData4 :=
  (.star cData7123)

def cData7174 : TypedTerm cData6886 cData4 :=
  (.mul cData7173 cData7123)

def cData7175 : TypedFormula cData6886 :=
  (.eq cData7174 cData7055)

def cData7176 : TypedTerm cData6886 cData4 :=
  (.mul cData7109 cData7108)

def cData7177 : TypedTerm cData6886 cData4 :=
  (.mul cData7114 cData7113)

def cData7178 : TypedTerm cData6886 cData4 :=
  (.add cData7176 cData7177)

def cData7179 : TypedFormula cData6886 :=
  (.eq cData7178 cData7055)

def cData7180 : TypedFormula cData6886 :=
  (.conj cData7175 cData7179)

def cData7181 : TypedFormula cData6886 :=
  (.conj cData7172 cData7180)

def cData7182 : TypedFormula cData6886 :=
  (.conj cData7166 cData7181)

def cData7183 : List (TypedFormula cData6886) :=
  [cData7005, cData7025, cData7062, cData7103, cData7153, cData7182]

def cData7184 : TypedTerm cData6887 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData7185 : TypedTerm cData6887 cData11 :=
  (.snd cData7184)

def cData7186 : TypedTerm cData6887 cData10 :=
  (.snd cData7185)

def cData7187 : TypedTerm cData6887 cData9 :=
  (.snd cData7186)

def cData7188 : TypedTerm cData6887 cData8 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData7189 : TypedTerm cData6887 cData6 :=
  (.app cData7187 cData7188)

def cData7190 : List Ty :=
  [cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7191 : TypedTerm cData7190 cData16 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData7192 : List Ty :=
  [cData15, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7193 : TypedTerm cData7192 cData15 :=
  (.bound .zero)

def cData7194 : TypedTerm cData7192 cData4 :=
  (.fst cData7193)

def cData7195 : TypedTerm cData7192 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7196 : TypedTerm cData7192 cData4 :=
  .one

def cData7197 : TypedTerm cData7192 cData5 :=
  (.bound (.succ .zero))

def cData7198 : TypedTerm cData7192 cData4 :=
  (.fst cData7197)

def cData7199 : TypedTerm cData7192 cData5 :=
  (.snd cData7193)

def cData7200 : TypedTerm cData7192 cData4 :=
  (.fst cData7199)

def cData7201 : TypedTerm cData7192 cData4 :=
  (.star cData7200)

def cData7202 : TypedTerm cData7192 cData4 :=
  (.mul cData7198 cData7201)

def cData7203 : TypedTerm cData7192 cData4 :=
  (.snd cData7197)

def cData7204 : TypedTerm cData7192 cData4 :=
  (.snd cData7199)

def cData7205 : TypedTerm cData7192 cData4 :=
  (.star cData7204)

def cData7206 : TypedTerm cData7192 cData4 :=
  (.mul cData7203 cData7205)

def cData7207 : TypedTerm cData7192 cData4 :=
  (.add cData7202 cData7206)

def cData7208 : TypedTerm cData7192 cData4 :=
  (.add cData7196 cData7207)

def cData7209 : TypedTerm cData7192 cData4 :=
  (.mul cData7208 cData7208)

def cData7210 : TypedTerm cData7192 cData4 :=
  (.mul cData7209 cData7208)

def cData7211 : TypedTerm cData7192 cData4 :=
  (.neg cData7207)

def cData7212 : TypedTerm cData7192 cData4 :=
  (.add cData7196 cData7211)

def cData7213 : TypedTerm cData7192 cData4 :=
  (.mul cData7212 cData7212)

def cData7214 : TypedTerm cData7192 cData4 :=
  (.mul cData7213 cData7212)

def cData7215 : TypedTerm cData7192 cData4 :=
  (.inv cData7214)

def cData7216 : TypedTerm cData7192 cData4 :=
  (.ite cData7195 cData7210 cData7215)

def cData7217 : TypedTerm cData7192 cData4 :=
  (.mul cData7194 cData7216)

def cData7218 : TypedTerm cData7190 cData4 :=
  (.sum cData7191 cData7217)

def cData7219 : TypedTerm cData6887 cData6 :=
  (.lam cData7218)

def cData7220 : TypedFormula cData6887 :=
  (.eq cData7189 cData7219)

def cData7221 : TypedTerm cData6887 cData5 :=
  (.fst cData7186)

def cData7222 : TypedTerm cData6887 cData4 :=
  (.fst cData7221)

def cData7223 : TypedTerm cData6887 cData4 :=
  (.star cData7222)

def cData7224 : TypedTerm cData6887 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData7225 : TypedTerm cData6887 cData4 :=
  (.fst cData7224)

def cData7226 : TypedTerm cData6887 cData4 :=
  (.mul cData7223 cData7225)

def cData7227 : TypedTerm cData6887 cData4 :=
  (.snd cData7221)

def cData7228 : TypedTerm cData6887 cData4 :=
  (.star cData7227)

def cData7229 : TypedTerm cData6887 cData4 :=
  (.snd cData7224)

def cData7230 : TypedTerm cData6887 cData4 :=
  (.mul cData7228 cData7229)

def cData7231 : TypedTerm cData6887 cData4 :=
  (.add cData7226 cData7230)

def cData7232 : TypedTerm cData6887 cData4 :=
  .zero

def cData7233 : TypedFormula cData6887 :=
  (.eq cData7231 cData7232)

def cData7234 : TypedTerm cData6887 cData4 :=
  (.mul cData7222 cData7229)

def cData7235 : TypedTerm cData6887 cData4 :=
  (.mul cData7227 cData7225)

def cData7236 : TypedTerm cData6887 cData4 :=
  (.neg cData7235)

def cData7237 : TypedTerm cData6887 cData4 :=
  (.add cData7234 cData7236)

def cData7238 : TypedTerm cData6887 cData4 :=
  (.fst cData7185)

def cData7239 : TypedFormula cData6887 :=
  (.eq cData7237 cData7238)

def cData7240 : TypedFormula cData6887 :=
  (.conj cData7233 cData7239)

def cData7241 : TypedTerm cData6887 cData7 :=
  (.fst cData7184)

def cData7242 : List Ty :=
  [cData5, cData5, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7243 : TypedTerm cData7242 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7244 : TypedTerm cData7242 cData4 :=
  .one

def cData7245 : TypedTerm cData7242 cData5 :=
  (.bound (.succ .zero))

def cData7246 : TypedTerm cData7242 cData4 :=
  (.fst cData7245)

def cData7247 : TypedTerm cData7242 cData5 :=
  (.bound .zero)

def cData7248 : TypedTerm cData7242 cData4 :=
  (.fst cData7247)

def cData7249 : TypedTerm cData7242 cData4 :=
  (.star cData7248)

def cData7250 : TypedTerm cData7242 cData4 :=
  (.mul cData7246 cData7249)

def cData7251 : TypedTerm cData7242 cData4 :=
  (.snd cData7245)

def cData7252 : TypedTerm cData7242 cData4 :=
  (.snd cData7247)

def cData7253 : TypedTerm cData7242 cData4 :=
  (.star cData7252)

def cData7254 : TypedTerm cData7242 cData4 :=
  (.mul cData7251 cData7253)

def cData7255 : TypedTerm cData7242 cData4 :=
  (.add cData7250 cData7254)

def cData7256 : TypedTerm cData7242 cData4 :=
  (.add cData7244 cData7255)

def cData7257 : TypedTerm cData7242 cData4 :=
  (.mul cData7256 cData7256)

def cData7258 : TypedTerm cData7242 cData4 :=
  (.mul cData7257 cData7256)

def cData7259 : TypedTerm cData7242 cData4 :=
  (.neg cData7255)

def cData7260 : TypedTerm cData7242 cData4 :=
  (.add cData7244 cData7259)

def cData7261 : TypedTerm cData7242 cData4 :=
  (.mul cData7260 cData7260)

def cData7262 : TypedTerm cData7242 cData4 :=
  (.mul cData7261 cData7260)

def cData7263 : TypedTerm cData7242 cData4 :=
  (.inv cData7262)

def cData7264 : TypedTerm cData7242 cData4 :=
  (.ite cData7243 cData7258 cData7263)

def cData7265 : TypedTerm cData7190 cData6 :=
  (.lam cData7264)

def cData7266 : TypedTerm cData6887 cData7 :=
  (.lam cData7265)

def cData7267 : TypedFormula cData6887 :=
  (.eq cData7241 cData7266)

def cData7268 : TypedTerm cData6887 cData4 :=
  (.star cData7238)

def cData7269 : TypedTerm cData6887 cData4 :=
  (.mul cData7268 cData7238)

def cData7270 : TypedTerm cData6887 cData4 :=
  .one

def cData7271 : TypedFormula cData6887 :=
  (.eq cData7269 cData7270)

def cData7272 : TypedTerm cData6887 cData4 :=
  (.mul cData7223 cData7222)

def cData7273 : TypedTerm cData6887 cData4 :=
  (.mul cData7228 cData7227)

def cData7274 : TypedTerm cData6887 cData4 :=
  (.add cData7272 cData7273)

def cData7275 : TypedFormula cData6887 :=
  (.eq cData7274 cData7270)

def cData7276 : TypedFormula cData6887 :=
  (.conj cData7271 cData7275)

def cData7277 : TypedFormula cData6887 :=
  (.conj cData7267 cData7276)

def cData7278 : List Ty :=
  [cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7279 : List Ty :=
  [cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7280 : TypedTerm cData7279 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7281 : TypedTerm cData7279 cData11 :=
  (.snd cData7280)

def cData7282 : TypedTerm cData7279 cData10 :=
  (.snd cData7281)

def cData7283 : TypedTerm cData7279 cData9 :=
  (.snd cData7282)

def cData7284 : TypedTerm cData7279 cData8 :=
  (.bound (.succ .zero))

def cData7285 : TypedTerm cData7279 cData6 :=
  (.app cData7283 cData7284)

def cData7286 : List Ty :=
  [cData5, cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7287 : TypedTerm cData7286 cData16 :=
  (.bound (.succ .zero))

def cData7288 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7289 : TypedTerm cData7288 cData15 :=
  (.bound .zero)

def cData7290 : TypedTerm cData7288 cData4 :=
  (.fst cData7289)

def cData7291 : TypedTerm cData7288 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7292 : TypedTerm cData7288 cData4 :=
  .one

def cData7293 : TypedTerm cData7288 cData5 :=
  (.bound (.succ .zero))

def cData7294 : TypedTerm cData7288 cData4 :=
  (.fst cData7293)

def cData7295 : TypedTerm cData7288 cData5 :=
  (.snd cData7289)

def cData7296 : TypedTerm cData7288 cData4 :=
  (.fst cData7295)

def cData7297 : TypedTerm cData7288 cData4 :=
  (.star cData7296)

def cData7298 : TypedTerm cData7288 cData4 :=
  (.mul cData7294 cData7297)

def cData7299 : TypedTerm cData7288 cData4 :=
  (.snd cData7293)

def cData7300 : TypedTerm cData7288 cData4 :=
  (.snd cData7295)

def cData7301 : TypedTerm cData7288 cData4 :=
  (.star cData7300)

def cData7302 : TypedTerm cData7288 cData4 :=
  (.mul cData7299 cData7301)

def cData7303 : TypedTerm cData7288 cData4 :=
  (.add cData7298 cData7302)

def cData7304 : TypedTerm cData7288 cData4 :=
  (.add cData7292 cData7303)

def cData7305 : TypedTerm cData7288 cData4 :=
  (.mul cData7304 cData7304)

def cData7306 : TypedTerm cData7288 cData4 :=
  (.mul cData7305 cData7304)

def cData7307 : TypedTerm cData7288 cData4 :=
  (.neg cData7303)

def cData7308 : TypedTerm cData7288 cData4 :=
  (.add cData7292 cData7307)

def cData7309 : TypedTerm cData7288 cData4 :=
  (.mul cData7308 cData7308)

def cData7310 : TypedTerm cData7288 cData4 :=
  (.mul cData7309 cData7308)

def cData7311 : TypedTerm cData7288 cData4 :=
  (.inv cData7310)

def cData7312 : TypedTerm cData7288 cData4 :=
  (.ite cData7291 cData7306 cData7311)

def cData7313 : TypedTerm cData7288 cData4 :=
  (.mul cData7290 cData7312)

def cData7314 : TypedTerm cData7286 cData4 :=
  (.sum cData7287 cData7313)

def cData7315 : TypedTerm cData7279 cData6 :=
  (.lam cData7314)

def cData7316 : TypedFormula cData7279 :=
  (.eq cData7285 cData7315)

def cData7317 : TypedFormula cData7278 :=
  (.ex cData16 cData7316)

def cData7318 : TypedFormula cData6887 :=
  (.all cData8 cData7317)

def cData7319 : TypedTerm cData6887 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7320 : TypedTerm cData6887 cData11 :=
  (.snd cData7319)

def cData7321 : TypedTerm cData6887 cData10 :=
  (.snd cData7320)

def cData7322 : TypedTerm cData6887 cData5 :=
  (.fst cData7321)

def cData7323 : TypedTerm cData6887 cData4 :=
  (.fst cData7322)

def cData7324 : TypedTerm cData6887 cData4 :=
  (.star cData7323)

def cData7325 : TypedTerm cData6887 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7326 : TypedTerm cData6887 cData4 :=
  (.fst cData7325)

def cData7327 : TypedTerm cData6887 cData4 :=
  (.mul cData7324 cData7326)

def cData7328 : TypedTerm cData6887 cData4 :=
  (.snd cData7322)

def cData7329 : TypedTerm cData6887 cData4 :=
  (.star cData7328)

def cData7330 : TypedTerm cData6887 cData4 :=
  (.snd cData7325)

def cData7331 : TypedTerm cData6887 cData4 :=
  (.mul cData7329 cData7330)

def cData7332 : TypedTerm cData6887 cData4 :=
  (.add cData7327 cData7331)

def cData7333 : TypedFormula cData6887 :=
  (.eq cData7332 cData7232)

def cData7334 : TypedTerm cData6887 cData4 :=
  (.mul cData7323 cData7330)

def cData7335 : TypedTerm cData6887 cData4 :=
  (.mul cData7328 cData7326)

def cData7336 : TypedTerm cData6887 cData4 :=
  (.neg cData7335)

def cData7337 : TypedTerm cData6887 cData4 :=
  (.add cData7334 cData7336)

def cData7338 : TypedTerm cData6887 cData4 :=
  (.fst cData7320)

def cData7339 : TypedFormula cData6887 :=
  (.eq cData7337 cData7338)

def cData7340 : TypedFormula cData6887 :=
  (.conj cData7333 cData7339)

def cData7341 : TypedTerm cData7190 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7342 : TypedTerm cData7190 cData11 :=
  (.snd cData7341)

def cData7343 : TypedTerm cData7190 cData10 :=
  (.snd cData7342)

def cData7344 : TypedTerm cData7190 cData5 :=
  (.fst cData7343)

def cData7345 : TypedTerm cData7190 cData4 :=
  (.fst cData7344)

def cData7346 : TypedTerm cData7190 cData4 :=
  (.star cData7345)

def cData7347 : TypedTerm cData7190 cData5 :=
  (.bound .zero)

def cData7348 : TypedTerm cData7190 cData4 :=
  (.fst cData7347)

def cData7349 : TypedTerm cData7190 cData4 :=
  (.mul cData7346 cData7348)

def cData7350 : TypedTerm cData7190 cData4 :=
  (.snd cData7344)

def cData7351 : TypedTerm cData7190 cData4 :=
  (.star cData7350)

def cData7352 : TypedTerm cData7190 cData4 :=
  (.snd cData7347)

def cData7353 : TypedTerm cData7190 cData4 :=
  (.mul cData7351 cData7352)

def cData7354 : TypedTerm cData7190 cData4 :=
  (.add cData7349 cData7353)

def cData7355 : TypedTerm cData7190 cData4 :=
  .zero

def cData7356 : TypedFormula cData7190 :=
  (.eq cData7354 cData7355)

def cData7357 : TypedTerm cData7190 cData4 :=
  (.mul cData7345 cData7352)

def cData7358 : TypedTerm cData7190 cData4 :=
  (.mul cData7350 cData7348)

def cData7359 : TypedTerm cData7190 cData4 :=
  (.neg cData7358)

def cData7360 : TypedTerm cData7190 cData4 :=
  (.add cData7357 cData7359)

def cData7361 : TypedTerm cData7190 cData4 :=
  (.fst cData7342)

def cData7362 : TypedFormula cData7190 :=
  (.eq cData7360 cData7361)

def cData7363 : TypedFormula cData7190 :=
  (.conj cData7356 cData7362)

def cData7364 : TypedTerm cData7190 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7365 : TypedFormula cData7190 :=
  (.eq cData7347 cData7364)

def cData7366 : TypedFormula cData7190 :=
  (.imp cData7363 cData7365)

def cData7367 : TypedFormula cData6887 :=
  (.all cData5 cData7366)

def cData7368 : TypedFormula cData6887 :=
  (.conj cData7340 cData7367)

def cData7369 : TypedTerm cData7279 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7370 : TypedTerm cData7279 cData11 :=
  (.snd cData7369)

def cData7371 : TypedTerm cData7279 cData10 :=
  (.snd cData7370)

def cData7372 : TypedTerm cData7279 cData9 :=
  (.snd cData7371)

def cData7373 : TypedTerm cData7279 cData6 :=
  (.app cData7372 cData7284)

def cData7374 : TypedTerm cData7288 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData7375 : TypedTerm cData7288 cData4 :=
  (.ite cData7374 cData7306 cData7311)

def cData7376 : TypedTerm cData7288 cData4 :=
  (.mul cData7290 cData7375)

def cData7377 : TypedTerm cData7286 cData4 :=
  (.sum cData7287 cData7376)

def cData7378 : TypedTerm cData7279 cData6 :=
  (.lam cData7377)

def cData7379 : TypedFormula cData7279 :=
  (.eq cData7373 cData7378)

def cData7380 : TypedFormula cData7278 :=
  (.ex cData16 cData7379)

def cData7381 : TypedFormula cData6887 :=
  (.all cData8 cData7380)

def cData7382 : TypedTerm cData6887 cData7 :=
  (.fst cData7319)

def cData7383 : TypedTerm cData7242 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7384 : TypedTerm cData7242 cData4 :=
  (.ite cData7383 cData7258 cData7263)

def cData7385 : TypedTerm cData7190 cData6 :=
  (.lam cData7384)

def cData7386 : TypedTerm cData6887 cData7 :=
  (.lam cData7385)

def cData7387 : TypedFormula cData6887 :=
  (.eq cData7382 cData7386)

def cData7388 : TypedTerm cData6887 cData4 :=
  (.star cData7338)

def cData7389 : TypedTerm cData6887 cData4 :=
  (.mul cData7388 cData7338)

def cData7390 : TypedFormula cData6887 :=
  (.eq cData7389 cData7270)

def cData7391 : TypedTerm cData6887 cData4 :=
  (.mul cData7324 cData7323)

def cData7392 : TypedTerm cData6887 cData4 :=
  (.mul cData7329 cData7328)

def cData7393 : TypedTerm cData6887 cData4 :=
  (.add cData7391 cData7392)

def cData7394 : TypedFormula cData6887 :=
  (.eq cData7393 cData7270)

def cData7395 : TypedFormula cData6887 :=
  (.conj cData7390 cData7394)

def cData7396 : TypedFormula cData6887 :=
  (.conj cData7387 cData7395)

def cData7397 : TypedFormula cData6887 :=
  (.conj cData7381 cData7396)

def cData7398 : List (TypedFormula cData6887) :=
  [cData7220, cData7240, cData7277, cData7318, cData7368, cData7397]

def cData7399 : TypedTerm cData6888 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7400 : TypedTerm cData6888 cData11 :=
  (.snd cData7399)

def cData7401 : TypedTerm cData6888 cData10 :=
  (.snd cData7400)

def cData7402 : TypedTerm cData6888 cData9 :=
  (.snd cData7401)

def cData7403 : TypedTerm cData6888 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData7404 : TypedTerm cData6888 cData6 :=
  (.app cData7402 cData7403)

def cData7405 : List Ty :=
  [cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7406 : TypedTerm cData7405 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData7407 : List Ty :=
  [cData15, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7408 : TypedTerm cData7407 cData15 :=
  (.bound .zero)

def cData7409 : TypedTerm cData7407 cData4 :=
  (.fst cData7408)

def cData7410 : TypedTerm cData7407 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7411 : TypedTerm cData7407 cData4 :=
  .one

def cData7412 : TypedTerm cData7407 cData5 :=
  (.bound (.succ .zero))

def cData7413 : TypedTerm cData7407 cData4 :=
  (.fst cData7412)

def cData7414 : TypedTerm cData7407 cData5 :=
  (.snd cData7408)

def cData7415 : TypedTerm cData7407 cData4 :=
  (.fst cData7414)

def cData7416 : TypedTerm cData7407 cData4 :=
  (.star cData7415)

def cData7417 : TypedTerm cData7407 cData4 :=
  (.mul cData7413 cData7416)

def cData7418 : TypedTerm cData7407 cData4 :=
  (.snd cData7412)

def cData7419 : TypedTerm cData7407 cData4 :=
  (.snd cData7414)

def cData7420 : TypedTerm cData7407 cData4 :=
  (.star cData7419)

def cData7421 : TypedTerm cData7407 cData4 :=
  (.mul cData7418 cData7420)

def cData7422 : TypedTerm cData7407 cData4 :=
  (.add cData7417 cData7421)

def cData7423 : TypedTerm cData7407 cData4 :=
  (.add cData7411 cData7422)

def cData7424 : TypedTerm cData7407 cData4 :=
  (.mul cData7423 cData7423)

def cData7425 : TypedTerm cData7407 cData4 :=
  (.mul cData7424 cData7423)

def cData7426 : TypedTerm cData7407 cData4 :=
  (.neg cData7422)

def cData7427 : TypedTerm cData7407 cData4 :=
  (.add cData7411 cData7426)

def cData7428 : TypedTerm cData7407 cData4 :=
  (.mul cData7427 cData7427)

def cData7429 : TypedTerm cData7407 cData4 :=
  (.mul cData7428 cData7427)

def cData7430 : TypedTerm cData7407 cData4 :=
  (.inv cData7429)

def cData7431 : TypedTerm cData7407 cData4 :=
  (.ite cData7410 cData7425 cData7430)

def cData7432 : TypedTerm cData7407 cData4 :=
  (.mul cData7409 cData7431)

def cData7433 : TypedTerm cData7405 cData4 :=
  (.sum cData7406 cData7432)

def cData7434 : TypedTerm cData6888 cData6 :=
  (.lam cData7433)

def cData7435 : TypedFormula cData6888 :=
  (.eq cData7404 cData7434)

def cData7436 : TypedTerm cData6888 cData5 :=
  (.fst cData7401)

def cData7437 : TypedTerm cData6888 cData4 :=
  (.fst cData7436)

def cData7438 : TypedTerm cData6888 cData4 :=
  (.star cData7437)

def cData7439 : TypedTerm cData6888 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData7440 : TypedTerm cData6888 cData4 :=
  (.fst cData7439)

def cData7441 : TypedTerm cData6888 cData4 :=
  (.mul cData7438 cData7440)

def cData7442 : TypedTerm cData6888 cData4 :=
  (.snd cData7436)

def cData7443 : TypedTerm cData6888 cData4 :=
  (.star cData7442)

def cData7444 : TypedTerm cData6888 cData4 :=
  (.snd cData7439)

def cData7445 : TypedTerm cData6888 cData4 :=
  (.mul cData7443 cData7444)

def cData7446 : TypedTerm cData6888 cData4 :=
  (.add cData7441 cData7445)

def cData7447 : TypedTerm cData6888 cData4 :=
  .zero

def cData7448 : TypedFormula cData6888 :=
  (.eq cData7446 cData7447)

def cData7449 : TypedTerm cData6888 cData4 :=
  (.mul cData7437 cData7444)

def cData7450 : TypedTerm cData6888 cData4 :=
  (.mul cData7442 cData7440)

def cData7451 : TypedTerm cData6888 cData4 :=
  (.neg cData7450)

def cData7452 : TypedTerm cData6888 cData4 :=
  (.add cData7449 cData7451)

def cData7453 : TypedTerm cData6888 cData4 :=
  (.fst cData7400)

def cData7454 : TypedFormula cData6888 :=
  (.eq cData7452 cData7453)

def cData7455 : TypedFormula cData6888 :=
  (.conj cData7448 cData7454)

def cData7456 : TypedTerm cData6888 cData7 :=
  (.fst cData7399)

def cData7457 : List Ty :=
  [cData5, cData5, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7458 : TypedTerm cData7457 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7459 : TypedTerm cData7457 cData4 :=
  .one

def cData7460 : TypedTerm cData7457 cData5 :=
  (.bound (.succ .zero))

def cData7461 : TypedTerm cData7457 cData4 :=
  (.fst cData7460)

def cData7462 : TypedTerm cData7457 cData5 :=
  (.bound .zero)

def cData7463 : TypedTerm cData7457 cData4 :=
  (.fst cData7462)

def cData7464 : TypedTerm cData7457 cData4 :=
  (.star cData7463)

def cData7465 : TypedTerm cData7457 cData4 :=
  (.mul cData7461 cData7464)

def cData7466 : TypedTerm cData7457 cData4 :=
  (.snd cData7460)

def cData7467 : TypedTerm cData7457 cData4 :=
  (.snd cData7462)

def cData7468 : TypedTerm cData7457 cData4 :=
  (.star cData7467)

def cData7469 : TypedTerm cData7457 cData4 :=
  (.mul cData7466 cData7468)

def cData7470 : TypedTerm cData7457 cData4 :=
  (.add cData7465 cData7469)

def cData7471 : TypedTerm cData7457 cData4 :=
  (.add cData7459 cData7470)

def cData7472 : TypedTerm cData7457 cData4 :=
  (.mul cData7471 cData7471)

def cData7473 : TypedTerm cData7457 cData4 :=
  (.mul cData7472 cData7471)

def cData7474 : TypedTerm cData7457 cData4 :=
  (.neg cData7470)

def cData7475 : TypedTerm cData7457 cData4 :=
  (.add cData7459 cData7474)

def cData7476 : TypedTerm cData7457 cData4 :=
  (.mul cData7475 cData7475)

def cData7477 : TypedTerm cData7457 cData4 :=
  (.mul cData7476 cData7475)

def cData7478 : TypedTerm cData7457 cData4 :=
  (.inv cData7477)

def cData7479 : TypedTerm cData7457 cData4 :=
  (.ite cData7458 cData7473 cData7478)

def cData7480 : TypedTerm cData7405 cData6 :=
  (.lam cData7479)

def cData7481 : TypedTerm cData6888 cData7 :=
  (.lam cData7480)

def cData7482 : TypedFormula cData6888 :=
  (.eq cData7456 cData7481)

def cData7483 : TypedTerm cData6888 cData4 :=
  (.star cData7453)

def cData7484 : TypedTerm cData6888 cData4 :=
  (.mul cData7483 cData7453)

def cData7485 : TypedTerm cData6888 cData4 :=
  .one

def cData7486 : TypedFormula cData6888 :=
  (.eq cData7484 cData7485)

def cData7487 : TypedTerm cData6888 cData4 :=
  (.mul cData7438 cData7437)

def cData7488 : TypedTerm cData6888 cData4 :=
  (.mul cData7443 cData7442)

def cData7489 : TypedTerm cData6888 cData4 :=
  (.add cData7487 cData7488)

def cData7490 : TypedFormula cData6888 :=
  (.eq cData7489 cData7485)

def cData7491 : TypedFormula cData6888 :=
  (.conj cData7486 cData7490)

def cData7492 : TypedFormula cData6888 :=
  (.conj cData7482 cData7491)

def cData7493 : List Ty :=
  [cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7494 : List Ty :=
  [cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7495 : TypedTerm cData7494 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7496 : TypedTerm cData7494 cData11 :=
  (.snd cData7495)

def cData7497 : TypedTerm cData7494 cData10 :=
  (.snd cData7496)

def cData7498 : TypedTerm cData7494 cData9 :=
  (.snd cData7497)

def cData7499 : TypedTerm cData7494 cData8 :=
  (.bound (.succ .zero))

def cData7500 : TypedTerm cData7494 cData6 :=
  (.app cData7498 cData7499)

def cData7501 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7502 : TypedTerm cData7501 cData16 :=
  (.bound (.succ .zero))

def cData7503 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7504 : TypedTerm cData7503 cData15 :=
  (.bound .zero)

def cData7505 : TypedTerm cData7503 cData4 :=
  (.fst cData7504)

def cData7506 : TypedTerm cData7503 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7507 : TypedTerm cData7503 cData4 :=
  .one

def cData7508 : TypedTerm cData7503 cData5 :=
  (.bound (.succ .zero))

def cData7509 : TypedTerm cData7503 cData4 :=
  (.fst cData7508)

def cData7510 : TypedTerm cData7503 cData5 :=
  (.snd cData7504)

def cData7511 : TypedTerm cData7503 cData4 :=
  (.fst cData7510)

def cData7512 : TypedTerm cData7503 cData4 :=
  (.star cData7511)

def cData7513 : TypedTerm cData7503 cData4 :=
  (.mul cData7509 cData7512)

def cData7514 : TypedTerm cData7503 cData4 :=
  (.snd cData7508)

def cData7515 : TypedTerm cData7503 cData4 :=
  (.snd cData7510)

def cData7516 : TypedTerm cData7503 cData4 :=
  (.star cData7515)

def cData7517 : TypedTerm cData7503 cData4 :=
  (.mul cData7514 cData7516)

def cData7518 : TypedTerm cData7503 cData4 :=
  (.add cData7513 cData7517)

def cData7519 : TypedTerm cData7503 cData4 :=
  (.add cData7507 cData7518)

def cData7520 : TypedTerm cData7503 cData4 :=
  (.mul cData7519 cData7519)

def cData7521 : TypedTerm cData7503 cData4 :=
  (.mul cData7520 cData7519)

def cData7522 : TypedTerm cData7503 cData4 :=
  (.neg cData7518)

def cData7523 : TypedTerm cData7503 cData4 :=
  (.add cData7507 cData7522)

def cData7524 : TypedTerm cData7503 cData4 :=
  (.mul cData7523 cData7523)

def cData7525 : TypedTerm cData7503 cData4 :=
  (.mul cData7524 cData7523)

def cData7526 : TypedTerm cData7503 cData4 :=
  (.inv cData7525)

def cData7527 : TypedTerm cData7503 cData4 :=
  (.ite cData7506 cData7521 cData7526)

def cData7528 : TypedTerm cData7503 cData4 :=
  (.mul cData7505 cData7527)

def cData7529 : TypedTerm cData7501 cData4 :=
  (.sum cData7502 cData7528)

def cData7530 : TypedTerm cData7494 cData6 :=
  (.lam cData7529)

def cData7531 : TypedFormula cData7494 :=
  (.eq cData7500 cData7530)

def cData7532 : TypedFormula cData7493 :=
  (.ex cData16 cData7531)

def cData7533 : TypedFormula cData6888 :=
  (.all cData8 cData7532)

def cData7534 : TypedTerm cData6888 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7535 : TypedTerm cData6888 cData11 :=
  (.snd cData7534)

def cData7536 : TypedTerm cData6888 cData10 :=
  (.snd cData7535)

def cData7537 : TypedTerm cData6888 cData5 :=
  (.fst cData7536)

def cData7538 : TypedTerm cData6888 cData4 :=
  (.fst cData7537)

def cData7539 : TypedTerm cData6888 cData4 :=
  (.star cData7538)

def cData7540 : TypedTerm cData6888 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7541 : TypedTerm cData6888 cData4 :=
  (.fst cData7540)

def cData7542 : TypedTerm cData6888 cData4 :=
  (.mul cData7539 cData7541)

def cData7543 : TypedTerm cData6888 cData4 :=
  (.snd cData7537)

def cData7544 : TypedTerm cData6888 cData4 :=
  (.star cData7543)

def cData7545 : TypedTerm cData6888 cData4 :=
  (.snd cData7540)

def cData7546 : TypedTerm cData6888 cData4 :=
  (.mul cData7544 cData7545)

def cData7547 : TypedTerm cData6888 cData4 :=
  (.add cData7542 cData7546)

def cData7548 : TypedFormula cData6888 :=
  (.eq cData7547 cData7447)

def cData7549 : TypedTerm cData6888 cData4 :=
  (.mul cData7538 cData7545)

def cData7550 : TypedTerm cData6888 cData4 :=
  (.mul cData7543 cData7541)

def cData7551 : TypedTerm cData6888 cData4 :=
  (.neg cData7550)

def cData7552 : TypedTerm cData6888 cData4 :=
  (.add cData7549 cData7551)

def cData7553 : TypedTerm cData6888 cData4 :=
  (.fst cData7535)

def cData7554 : TypedFormula cData6888 :=
  (.eq cData7552 cData7553)

def cData7555 : TypedFormula cData6888 :=
  (.conj cData7548 cData7554)

def cData7556 : TypedTerm cData7405 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7557 : TypedTerm cData7405 cData11 :=
  (.snd cData7556)

def cData7558 : TypedTerm cData7405 cData10 :=
  (.snd cData7557)

def cData7559 : TypedTerm cData7405 cData5 :=
  (.fst cData7558)

def cData7560 : TypedTerm cData7405 cData4 :=
  (.fst cData7559)

def cData7561 : TypedTerm cData7405 cData4 :=
  (.star cData7560)

def cData7562 : TypedTerm cData7405 cData5 :=
  (.bound .zero)

def cData7563 : TypedTerm cData7405 cData4 :=
  (.fst cData7562)

def cData7564 : TypedTerm cData7405 cData4 :=
  (.mul cData7561 cData7563)

def cData7565 : TypedTerm cData7405 cData4 :=
  (.snd cData7559)

def cData7566 : TypedTerm cData7405 cData4 :=
  (.star cData7565)

def cData7567 : TypedTerm cData7405 cData4 :=
  (.snd cData7562)

def cData7568 : TypedTerm cData7405 cData4 :=
  (.mul cData7566 cData7567)

def cData7569 : TypedTerm cData7405 cData4 :=
  (.add cData7564 cData7568)

def cData7570 : TypedTerm cData7405 cData4 :=
  .zero

def cData7571 : TypedFormula cData7405 :=
  (.eq cData7569 cData7570)

def cData7572 : TypedTerm cData7405 cData4 :=
  (.mul cData7560 cData7567)

def cData7573 : TypedTerm cData7405 cData4 :=
  (.mul cData7565 cData7563)

def cData7574 : TypedTerm cData7405 cData4 :=
  (.neg cData7573)

def cData7575 : TypedTerm cData7405 cData4 :=
  (.add cData7572 cData7574)

def cData7576 : TypedTerm cData7405 cData4 :=
  (.fst cData7557)

def cData7577 : TypedFormula cData7405 :=
  (.eq cData7575 cData7576)

def cData7578 : TypedFormula cData7405 :=
  (.conj cData7571 cData7577)

def cData7579 : TypedTerm cData7405 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7580 : TypedFormula cData7405 :=
  (.eq cData7562 cData7579)

def cData7581 : TypedFormula cData7405 :=
  (.imp cData7578 cData7580)

def cData7582 : TypedFormula cData6888 :=
  (.all cData5 cData7581)

def cData7583 : TypedFormula cData6888 :=
  (.conj cData7555 cData7582)

def cData7584 : TypedTerm cData7494 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7585 : TypedTerm cData7494 cData11 :=
  (.snd cData7584)

def cData7586 : TypedTerm cData7494 cData10 :=
  (.snd cData7585)

def cData7587 : TypedTerm cData7494 cData9 :=
  (.snd cData7586)

def cData7588 : TypedTerm cData7494 cData6 :=
  (.app cData7587 cData7499)

def cData7589 : TypedTerm cData7503 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData7590 : TypedTerm cData7503 cData4 :=
  (.ite cData7589 cData7521 cData7526)

def cData7591 : TypedTerm cData7503 cData4 :=
  (.mul cData7505 cData7590)

def cData7592 : TypedTerm cData7501 cData4 :=
  (.sum cData7502 cData7591)

def cData7593 : TypedTerm cData7494 cData6 :=
  (.lam cData7592)

def cData7594 : TypedFormula cData7494 :=
  (.eq cData7588 cData7593)

def cData7595 : TypedFormula cData7493 :=
  (.ex cData16 cData7594)

def cData7596 : TypedFormula cData6888 :=
  (.all cData8 cData7595)

def cData7597 : TypedTerm cData6888 cData7 :=
  (.fst cData7534)

def cData7598 : TypedTerm cData7457 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData7599 : TypedTerm cData7457 cData4 :=
  (.ite cData7598 cData7473 cData7478)

def cData7600 : TypedTerm cData7405 cData6 :=
  (.lam cData7599)

def cData7601 : TypedTerm cData6888 cData7 :=
  (.lam cData7600)

def cData7602 : TypedFormula cData6888 :=
  (.eq cData7597 cData7601)

def cData7603 : TypedTerm cData6888 cData4 :=
  (.star cData7553)

def cData7604 : TypedTerm cData6888 cData4 :=
  (.mul cData7603 cData7553)

def cData7605 : TypedFormula cData6888 :=
  (.eq cData7604 cData7485)

def cData7606 : TypedTerm cData6888 cData4 :=
  (.mul cData7539 cData7538)

def cData7607 : TypedTerm cData6888 cData4 :=
  (.mul cData7544 cData7543)

def cData7608 : TypedTerm cData6888 cData4 :=
  (.add cData7606 cData7607)

def cData7609 : TypedFormula cData6888 :=
  (.eq cData7608 cData7485)

def cData7610 : TypedFormula cData6888 :=
  (.conj cData7605 cData7609)

def cData7611 : TypedFormula cData6888 :=
  (.conj cData7602 cData7610)

def cData7612 : TypedFormula cData6888 :=
  (.conj cData7596 cData7611)

def cData7613 : List (TypedFormula cData6888) :=
  [cData7435, cData7455, cData7492, cData7533, cData7583, cData7612]

def cData7614 : TypedTerm cData6889 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7615 : TypedTerm cData6889 cData11 :=
  (.snd cData7614)

def cData7616 : TypedTerm cData6889 cData10 :=
  (.snd cData7615)

def cData7617 : TypedTerm cData6889 cData9 :=
  (.snd cData7616)

def cData7618 : TypedTerm cData6889 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData7619 : TypedTerm cData6889 cData6 :=
  (.app cData7617 cData7618)

def cData7620 : List Ty :=
  [cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7621 : TypedTerm cData7620 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData7622 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7623 : TypedTerm cData7622 cData15 :=
  (.bound .zero)

def cData7624 : TypedTerm cData7622 cData4 :=
  (.fst cData7623)

def cData7625 : TypedTerm cData7622 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7626 : TypedTerm cData7622 cData4 :=
  .one

def cData7627 : TypedTerm cData7622 cData5 :=
  (.bound (.succ .zero))

def cData7628 : TypedTerm cData7622 cData4 :=
  (.fst cData7627)

def cData7629 : TypedTerm cData7622 cData5 :=
  (.snd cData7623)

def cData7630 : TypedTerm cData7622 cData4 :=
  (.fst cData7629)

def cData7631 : TypedTerm cData7622 cData4 :=
  (.star cData7630)

def cData7632 : TypedTerm cData7622 cData4 :=
  (.mul cData7628 cData7631)

def cData7633 : TypedTerm cData7622 cData4 :=
  (.snd cData7627)

def cData7634 : TypedTerm cData7622 cData4 :=
  (.snd cData7629)

def cData7635 : TypedTerm cData7622 cData4 :=
  (.star cData7634)

def cData7636 : TypedTerm cData7622 cData4 :=
  (.mul cData7633 cData7635)

def cData7637 : TypedTerm cData7622 cData4 :=
  (.add cData7632 cData7636)

def cData7638 : TypedTerm cData7622 cData4 :=
  (.add cData7626 cData7637)

def cData7639 : TypedTerm cData7622 cData4 :=
  (.mul cData7638 cData7638)

def cData7640 : TypedTerm cData7622 cData4 :=
  (.mul cData7639 cData7638)

def cData7641 : TypedTerm cData7622 cData4 :=
  (.neg cData7637)

def cData7642 : TypedTerm cData7622 cData4 :=
  (.add cData7626 cData7641)

def cData7643 : TypedTerm cData7622 cData4 :=
  (.mul cData7642 cData7642)

def cData7644 : TypedTerm cData7622 cData4 :=
  (.mul cData7643 cData7642)

def cData7645 : TypedTerm cData7622 cData4 :=
  (.inv cData7644)

def cData7646 : TypedTerm cData7622 cData4 :=
  (.ite cData7625 cData7640 cData7645)

def cData7647 : TypedTerm cData7622 cData4 :=
  (.mul cData7624 cData7646)

def cData7648 : TypedTerm cData7620 cData4 :=
  (.sum cData7621 cData7647)

def cData7649 : TypedTerm cData6889 cData6 :=
  (.lam cData7648)

def cData7650 : TypedFormula cData6889 :=
  (.eq cData7619 cData7649)

def cData7651 : TypedTerm cData6889 cData5 :=
  (.fst cData7616)

def cData7652 : TypedTerm cData6889 cData4 :=
  (.fst cData7651)

def cData7653 : TypedTerm cData6889 cData4 :=
  (.star cData7652)

def cData7654 : TypedTerm cData6889 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7655 : TypedTerm cData6889 cData4 :=
  (.fst cData7654)

def cData7656 : TypedTerm cData6889 cData4 :=
  (.mul cData7653 cData7655)

def cData7657 : TypedTerm cData6889 cData4 :=
  (.snd cData7651)

def cData7658 : TypedTerm cData6889 cData4 :=
  (.star cData7657)

def cData7659 : TypedTerm cData6889 cData4 :=
  (.snd cData7654)

def cData7660 : TypedTerm cData6889 cData4 :=
  (.mul cData7658 cData7659)

def cData7661 : TypedTerm cData6889 cData4 :=
  (.add cData7656 cData7660)

def cData7662 : TypedTerm cData6889 cData4 :=
  .zero

def cData7663 : TypedFormula cData6889 :=
  (.eq cData7661 cData7662)

def cData7664 : TypedTerm cData6889 cData4 :=
  (.mul cData7652 cData7659)

def cData7665 : TypedTerm cData6889 cData4 :=
  (.mul cData7657 cData7655)

def cData7666 : TypedTerm cData6889 cData4 :=
  (.neg cData7665)

def cData7667 : TypedTerm cData6889 cData4 :=
  (.add cData7664 cData7666)

def cData7668 : TypedTerm cData6889 cData4 :=
  (.fst cData7615)

def cData7669 : TypedFormula cData6889 :=
  (.eq cData7667 cData7668)

def cData7670 : TypedFormula cData6889 :=
  (.conj cData7663 cData7669)

def cData7671 : TypedTerm cData6889 cData7 :=
  (.fst cData7614)

def cData7672 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7673 : TypedTerm cData7672 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7674 : TypedTerm cData7672 cData4 :=
  .one

def cData7675 : TypedTerm cData7672 cData5 :=
  (.bound (.succ .zero))

def cData7676 : TypedTerm cData7672 cData4 :=
  (.fst cData7675)

def cData7677 : TypedTerm cData7672 cData5 :=
  (.bound .zero)

def cData7678 : TypedTerm cData7672 cData4 :=
  (.fst cData7677)

def cData7679 : TypedTerm cData7672 cData4 :=
  (.star cData7678)

def cData7680 : TypedTerm cData7672 cData4 :=
  (.mul cData7676 cData7679)

def cData7681 : TypedTerm cData7672 cData4 :=
  (.snd cData7675)

def cData7682 : TypedTerm cData7672 cData4 :=
  (.snd cData7677)

def cData7683 : TypedTerm cData7672 cData4 :=
  (.star cData7682)

def cData7684 : TypedTerm cData7672 cData4 :=
  (.mul cData7681 cData7683)

def cData7685 : TypedTerm cData7672 cData4 :=
  (.add cData7680 cData7684)

def cData7686 : TypedTerm cData7672 cData4 :=
  (.add cData7674 cData7685)

def cData7687 : TypedTerm cData7672 cData4 :=
  (.mul cData7686 cData7686)

def cData7688 : TypedTerm cData7672 cData4 :=
  (.mul cData7687 cData7686)

def cData7689 : TypedTerm cData7672 cData4 :=
  (.neg cData7685)

def cData7690 : TypedTerm cData7672 cData4 :=
  (.add cData7674 cData7689)

def cData7691 : TypedTerm cData7672 cData4 :=
  (.mul cData7690 cData7690)

def cData7692 : TypedTerm cData7672 cData4 :=
  (.mul cData7691 cData7690)

def cData7693 : TypedTerm cData7672 cData4 :=
  (.inv cData7692)

def cData7694 : TypedTerm cData7672 cData4 :=
  (.ite cData7673 cData7688 cData7693)

def cData7695 : TypedTerm cData7620 cData6 :=
  (.lam cData7694)

def cData7696 : TypedTerm cData6889 cData7 :=
  (.lam cData7695)

def cData7697 : TypedFormula cData6889 :=
  (.eq cData7671 cData7696)

def cData7698 : TypedTerm cData6889 cData4 :=
  (.star cData7668)

def cData7699 : TypedTerm cData6889 cData4 :=
  (.mul cData7698 cData7668)

def cData7700 : TypedTerm cData6889 cData4 :=
  .one

def cData7701 : TypedFormula cData6889 :=
  (.eq cData7699 cData7700)

def cData7702 : TypedTerm cData6889 cData4 :=
  (.mul cData7653 cData7652)

def cData7703 : TypedTerm cData6889 cData4 :=
  (.mul cData7658 cData7657)

def cData7704 : TypedTerm cData6889 cData4 :=
  (.add cData7702 cData7703)

def cData7705 : TypedFormula cData6889 :=
  (.eq cData7704 cData7700)

def cData7706 : TypedFormula cData6889 :=
  (.conj cData7701 cData7705)

def cData7707 : TypedFormula cData6889 :=
  (.conj cData7697 cData7706)

def cData7708 : List Ty :=
  [cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7709 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7710 : TypedTerm cData7709 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7711 : TypedTerm cData7709 cData11 :=
  (.snd cData7710)

def cData7712 : TypedTerm cData7709 cData10 :=
  (.snd cData7711)

def cData7713 : TypedTerm cData7709 cData9 :=
  (.snd cData7712)

def cData7714 : TypedTerm cData7709 cData8 :=
  (.bound (.succ .zero))

def cData7715 : TypedTerm cData7709 cData6 :=
  (.app cData7713 cData7714)

def cData7716 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7717 : TypedTerm cData7716 cData16 :=
  (.bound (.succ .zero))

def cData7718 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7719 : TypedTerm cData7718 cData15 :=
  (.bound .zero)

def cData7720 : TypedTerm cData7718 cData4 :=
  (.fst cData7719)

def cData7721 : TypedTerm cData7718 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData7722 : TypedTerm cData7718 cData4 :=
  .one

def cData7723 : TypedTerm cData7718 cData5 :=
  (.bound (.succ .zero))

def cData7724 : TypedTerm cData7718 cData4 :=
  (.fst cData7723)

def cData7725 : TypedTerm cData7718 cData5 :=
  (.snd cData7719)

def cData7726 : TypedTerm cData7718 cData4 :=
  (.fst cData7725)

def cData7727 : TypedTerm cData7718 cData4 :=
  (.star cData7726)

def cData7728 : TypedTerm cData7718 cData4 :=
  (.mul cData7724 cData7727)

def cData7729 : TypedTerm cData7718 cData4 :=
  (.snd cData7723)

def cData7730 : TypedTerm cData7718 cData4 :=
  (.snd cData7725)

def cData7731 : TypedTerm cData7718 cData4 :=
  (.star cData7730)

def cData7732 : TypedTerm cData7718 cData4 :=
  (.mul cData7729 cData7731)

def cData7733 : TypedTerm cData7718 cData4 :=
  (.add cData7728 cData7732)

def cData7734 : TypedTerm cData7718 cData4 :=
  (.add cData7722 cData7733)

def cData7735 : TypedTerm cData7718 cData4 :=
  (.mul cData7734 cData7734)

def cData7736 : TypedTerm cData7718 cData4 :=
  (.mul cData7735 cData7734)

def cData7737 : TypedTerm cData7718 cData4 :=
  (.neg cData7733)

def cData7738 : TypedTerm cData7718 cData4 :=
  (.add cData7722 cData7737)

def cData7739 : TypedTerm cData7718 cData4 :=
  (.mul cData7738 cData7738)

def cData7740 : TypedTerm cData7718 cData4 :=
  (.mul cData7739 cData7738)

def cData7741 : TypedTerm cData7718 cData4 :=
  (.inv cData7740)

def cData7742 : TypedTerm cData7718 cData4 :=
  (.ite cData7721 cData7736 cData7741)

def cData7743 : TypedTerm cData7718 cData4 :=
  (.mul cData7720 cData7742)

def cData7744 : TypedTerm cData7716 cData4 :=
  (.sum cData7717 cData7743)

def cData7745 : TypedTerm cData7709 cData6 :=
  (.lam cData7744)

def cData7746 : TypedFormula cData7709 :=
  (.eq cData7715 cData7745)

def cData7747 : TypedFormula cData7708 :=
  (.ex cData16 cData7746)

def cData7748 : TypedFormula cData6889 :=
  (.all cData8 cData7747)

def cData7749 : TypedTerm cData6889 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7750 : TypedTerm cData6889 cData11 :=
  (.snd cData7749)

def cData7751 : TypedTerm cData6889 cData10 :=
  (.snd cData7750)

def cData7752 : TypedTerm cData6889 cData5 :=
  (.fst cData7751)

def cData7753 : TypedTerm cData6889 cData4 :=
  (.fst cData7752)

def cData7754 : TypedTerm cData6889 cData4 :=
  (.star cData7753)

def cData7755 : TypedTerm cData6889 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData7756 : TypedTerm cData6889 cData4 :=
  (.fst cData7755)

def cData7757 : TypedTerm cData6889 cData4 :=
  (.mul cData7754 cData7756)

def cData7758 : TypedTerm cData6889 cData4 :=
  (.snd cData7752)

def cData7759 : TypedTerm cData6889 cData4 :=
  (.star cData7758)

def cData7760 : TypedTerm cData6889 cData4 :=
  (.snd cData7755)

def cData7761 : TypedTerm cData6889 cData4 :=
  (.mul cData7759 cData7760)

def cData7762 : TypedTerm cData6889 cData4 :=
  (.add cData7757 cData7761)

def cData7763 : TypedFormula cData6889 :=
  (.eq cData7762 cData7662)

def cData7764 : TypedTerm cData6889 cData4 :=
  (.mul cData7753 cData7760)

def cData7765 : TypedTerm cData6889 cData4 :=
  (.mul cData7758 cData7756)

def cData7766 : TypedTerm cData6889 cData4 :=
  (.neg cData7765)

def cData7767 : TypedTerm cData6889 cData4 :=
  (.add cData7764 cData7766)

def cData7768 : TypedTerm cData6889 cData4 :=
  (.fst cData7750)

def cData7769 : TypedFormula cData6889 :=
  (.eq cData7767 cData7768)

def cData7770 : TypedFormula cData6889 :=
  (.conj cData7763 cData7769)

def cData7771 : TypedTerm cData7620 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7772 : TypedTerm cData7620 cData11 :=
  (.snd cData7771)

def cData7773 : TypedTerm cData7620 cData10 :=
  (.snd cData7772)

def cData7774 : TypedTerm cData7620 cData5 :=
  (.fst cData7773)

def cData7775 : TypedTerm cData7620 cData4 :=
  (.fst cData7774)

def cData7776 : TypedTerm cData7620 cData4 :=
  (.star cData7775)

def cData7777 : TypedTerm cData7620 cData5 :=
  (.bound .zero)

def cData7778 : TypedTerm cData7620 cData4 :=
  (.fst cData7777)

def cData7779 : TypedTerm cData7620 cData4 :=
  (.mul cData7776 cData7778)

def cData7780 : TypedTerm cData7620 cData4 :=
  (.snd cData7774)

def cData7781 : TypedTerm cData7620 cData4 :=
  (.star cData7780)

def cData7782 : TypedTerm cData7620 cData4 :=
  (.snd cData7777)

def cData7783 : TypedTerm cData7620 cData4 :=
  (.mul cData7781 cData7782)

def cData7784 : TypedTerm cData7620 cData4 :=
  (.add cData7779 cData7783)

def cData7785 : TypedTerm cData7620 cData4 :=
  .zero

def cData7786 : TypedFormula cData7620 :=
  (.eq cData7784 cData7785)

def cData7787 : TypedTerm cData7620 cData4 :=
  (.mul cData7775 cData7782)

def cData7788 : TypedTerm cData7620 cData4 :=
  (.mul cData7780 cData7778)

def cData7789 : TypedTerm cData7620 cData4 :=
  (.neg cData7788)

def cData7790 : TypedTerm cData7620 cData4 :=
  (.add cData7787 cData7789)

def cData7791 : TypedTerm cData7620 cData4 :=
  (.fst cData7772)

def cData7792 : TypedFormula cData7620 :=
  (.eq cData7790 cData7791)

def cData7793 : TypedFormula cData7620 :=
  (.conj cData7786 cData7792)

def cData7794 : TypedTerm cData7620 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7795 : TypedFormula cData7620 :=
  (.eq cData7777 cData7794)

def cData7796 : TypedFormula cData7620 :=
  (.imp cData7793 cData7795)

def cData7797 : TypedFormula cData6889 :=
  (.all cData5 cData7796)

def cData7798 : TypedFormula cData6889 :=
  (.conj cData7770 cData7797)

def cData7799 : TypedTerm cData7709 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData7800 : TypedTerm cData7709 cData11 :=
  (.snd cData7799)

def cData7801 : TypedTerm cData7709 cData10 :=
  (.snd cData7800)

def cData7802 : TypedTerm cData7709 cData9 :=
  (.snd cData7801)

def cData7803 : TypedTerm cData7709 cData6 :=
  (.app cData7802 cData7714)

def cData7804 : TypedTerm cData7718 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData7805 : TypedTerm cData7718 cData4 :=
  (.ite cData7804 cData7736 cData7741)

def cData7806 : TypedTerm cData7718 cData4 :=
  (.mul cData7720 cData7805)

def cData7807 : TypedTerm cData7716 cData4 :=
  (.sum cData7717 cData7806)

def cData7808 : TypedTerm cData7709 cData6 :=
  (.lam cData7807)

def cData7809 : TypedFormula cData7709 :=
  (.eq cData7803 cData7808)

def cData7810 : TypedFormula cData7708 :=
  (.ex cData16 cData7809)

def cData7811 : TypedFormula cData6889 :=
  (.all cData8 cData7810)

def cData7812 : TypedTerm cData6889 cData7 :=
  (.fst cData7749)

def cData7813 : TypedTerm cData7672 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData7814 : TypedTerm cData7672 cData4 :=
  (.ite cData7813 cData7688 cData7693)

def cData7815 : TypedTerm cData7620 cData6 :=
  (.lam cData7814)

def cData7816 : TypedTerm cData6889 cData7 :=
  (.lam cData7815)

def cData7817 : TypedFormula cData6889 :=
  (.eq cData7812 cData7816)

def cData7818 : TypedTerm cData6889 cData4 :=
  (.star cData7768)

def cData7819 : TypedTerm cData6889 cData4 :=
  (.mul cData7818 cData7768)

def cData7820 : TypedFormula cData6889 :=
  (.eq cData7819 cData7700)

def cData7821 : TypedTerm cData6889 cData4 :=
  (.mul cData7754 cData7753)

def cData7822 : TypedTerm cData6889 cData4 :=
  (.mul cData7759 cData7758)

def cData7823 : TypedTerm cData6889 cData4 :=
  (.add cData7821 cData7822)

def cData7824 : TypedFormula cData6889 :=
  (.eq cData7823 cData7700)

def cData7825 : TypedFormula cData6889 :=
  (.conj cData7820 cData7824)

def cData7826 : TypedFormula cData6889 :=
  (.conj cData7817 cData7825)

def cData7827 : TypedFormula cData6889 :=
  (.conj cData7811 cData7826)

def cData7828 : List (TypedFormula cData6889) :=
  [cData7650, cData7670, cData7707, cData7748, cData7798, cData7827]

def cData7829 : TypedTerm cData6890 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData7830 : TypedTerm cData6890 cData11 :=
  (.snd cData7829)

def cData7831 : TypedTerm cData6890 cData10 :=
  (.snd cData7830)

def cData7832 : TypedTerm cData6890 cData9 :=
  (.snd cData7831)

def cData7833 : TypedTerm cData6890 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7834 : TypedTerm cData6890 cData6 :=
  (.app cData7832 cData7833)

def cData7835 : TypedTerm cData6891 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData7836 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7837 : TypedTerm cData7836 cData15 :=
  (.bound .zero)

def cData7838 : TypedTerm cData7836 cData4 :=
  (.fst cData7837)

def cData7839 : TypedTerm cData7836 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7840 : TypedTerm cData7836 cData4 :=
  .one

def cData7841 : TypedTerm cData7836 cData5 :=
  (.bound (.succ .zero))

def cData7842 : TypedTerm cData7836 cData4 :=
  (.fst cData7841)

def cData7843 : TypedTerm cData7836 cData5 :=
  (.snd cData7837)

def cData7844 : TypedTerm cData7836 cData4 :=
  (.fst cData7843)

def cData7845 : TypedTerm cData7836 cData4 :=
  (.star cData7844)

def cData7846 : TypedTerm cData7836 cData4 :=
  (.mul cData7842 cData7845)

def cData7847 : TypedTerm cData7836 cData4 :=
  (.snd cData7841)

def cData7848 : TypedTerm cData7836 cData4 :=
  (.snd cData7843)

def cData7849 : TypedTerm cData7836 cData4 :=
  (.star cData7848)

def cData7850 : TypedTerm cData7836 cData4 :=
  (.mul cData7847 cData7849)

def cData7851 : TypedTerm cData7836 cData4 :=
  (.add cData7846 cData7850)

def cData7852 : TypedTerm cData7836 cData4 :=
  (.add cData7840 cData7851)

def cData7853 : TypedTerm cData7836 cData4 :=
  (.mul cData7852 cData7852)

def cData7854 : TypedTerm cData7836 cData4 :=
  (.mul cData7853 cData7852)

def cData7855 : TypedTerm cData7836 cData4 :=
  (.neg cData7851)

def cData7856 : TypedTerm cData7836 cData4 :=
  (.add cData7840 cData7855)

def cData7857 : TypedTerm cData7836 cData4 :=
  (.mul cData7856 cData7856)

def cData7858 : TypedTerm cData7836 cData4 :=
  (.mul cData7857 cData7856)

def cData7859 : TypedTerm cData7836 cData4 :=
  (.inv cData7858)

def cData7860 : TypedTerm cData7836 cData4 :=
  (.ite cData7839 cData7854 cData7859)

def cData7861 : TypedTerm cData7836 cData4 :=
  (.mul cData7838 cData7860)

def cData7862 : TypedTerm cData6891 cData4 :=
  (.sum cData7835 cData7861)

def cData7863 : TypedTerm cData6890 cData6 :=
  (.lam cData7862)

def cData7864 : TypedFormula cData6890 :=
  (.eq cData7834 cData7863)

def cData7865 : TypedTerm cData6890 cData5 :=
  (.fst cData7831)

def cData7866 : TypedTerm cData6890 cData4 :=
  (.fst cData7865)

def cData7867 : TypedTerm cData6890 cData4 :=
  (.star cData7866)

def cData7868 : TypedTerm cData6890 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData7869 : TypedTerm cData6890 cData4 :=
  (.fst cData7868)

def cData7870 : TypedTerm cData6890 cData4 :=
  (.mul cData7867 cData7869)

def cData7871 : TypedTerm cData6890 cData4 :=
  (.snd cData7865)

def cData7872 : TypedTerm cData6890 cData4 :=
  (.star cData7871)

def cData7873 : TypedTerm cData6890 cData4 :=
  (.snd cData7868)

def cData7874 : TypedTerm cData6890 cData4 :=
  (.mul cData7872 cData7873)

def cData7875 : TypedTerm cData6890 cData4 :=
  (.add cData7870 cData7874)

def cData7876 : TypedTerm cData6890 cData4 :=
  .zero

def cData7877 : TypedFormula cData6890 :=
  (.eq cData7875 cData7876)

def cData7878 : TypedTerm cData6890 cData4 :=
  (.mul cData7866 cData7873)

def cData7879 : TypedTerm cData6890 cData4 :=
  (.mul cData7871 cData7869)

def cData7880 : TypedTerm cData6890 cData4 :=
  (.neg cData7879)

def cData7881 : TypedTerm cData6890 cData4 :=
  (.add cData7878 cData7880)

def cData7882 : TypedTerm cData6890 cData4 :=
  (.fst cData7830)

def cData7883 : TypedFormula cData6890 :=
  (.eq cData7881 cData7882)

def cData7884 : TypedFormula cData6890 :=
  (.conj cData7877 cData7883)

def cData7885 : TypedTerm cData6890 cData7 :=
  (.fst cData7829)

def cData7886 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7887 : TypedTerm cData7886 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7888 : TypedTerm cData7886 cData4 :=
  .one

def cData7889 : TypedTerm cData7886 cData5 :=
  (.bound (.succ .zero))

def cData7890 : TypedTerm cData7886 cData4 :=
  (.fst cData7889)

def cData7891 : TypedTerm cData7886 cData5 :=
  (.bound .zero)

def cData7892 : TypedTerm cData7886 cData4 :=
  (.fst cData7891)

def cData7893 : TypedTerm cData7886 cData4 :=
  (.star cData7892)

def cData7894 : TypedTerm cData7886 cData4 :=
  (.mul cData7890 cData7893)

def cData7895 : TypedTerm cData7886 cData4 :=
  (.snd cData7889)

def cData7896 : TypedTerm cData7886 cData4 :=
  (.snd cData7891)

def cData7897 : TypedTerm cData7886 cData4 :=
  (.star cData7896)

def cData7898 : TypedTerm cData7886 cData4 :=
  (.mul cData7895 cData7897)

def cData7899 : TypedTerm cData7886 cData4 :=
  (.add cData7894 cData7898)

def cData7900 : TypedTerm cData7886 cData4 :=
  (.add cData7888 cData7899)

def cData7901 : TypedTerm cData7886 cData4 :=
  (.mul cData7900 cData7900)

def cData7902 : TypedTerm cData7886 cData4 :=
  (.mul cData7901 cData7900)

def cData7903 : TypedTerm cData7886 cData4 :=
  (.neg cData7899)

def cData7904 : TypedTerm cData7886 cData4 :=
  (.add cData7888 cData7903)

def cData7905 : TypedTerm cData7886 cData4 :=
  (.mul cData7904 cData7904)

def cData7906 : TypedTerm cData7886 cData4 :=
  (.mul cData7905 cData7904)

def cData7907 : TypedTerm cData7886 cData4 :=
  (.inv cData7906)

def cData7908 : TypedTerm cData7886 cData4 :=
  (.ite cData7887 cData7902 cData7907)

def cData7909 : TypedTerm cData6891 cData6 :=
  (.lam cData7908)

def cData7910 : TypedTerm cData6890 cData7 :=
  (.lam cData7909)

def cData7911 : TypedFormula cData6890 :=
  (.eq cData7885 cData7910)

def cData7912 : TypedTerm cData6890 cData4 :=
  (.star cData7882)

def cData7913 : TypedTerm cData6890 cData4 :=
  (.mul cData7912 cData7882)

def cData7914 : TypedTerm cData6890 cData4 :=
  .one

def cData7915 : TypedFormula cData6890 :=
  (.eq cData7913 cData7914)

def cData7916 : TypedTerm cData6890 cData4 :=
  (.mul cData7867 cData7866)

def cData7917 : TypedTerm cData6890 cData4 :=
  (.mul cData7872 cData7871)

def cData7918 : TypedTerm cData6890 cData4 :=
  (.add cData7916 cData7917)

def cData7919 : TypedFormula cData6890 :=
  (.eq cData7918 cData7914)

def cData7920 : TypedFormula cData6890 :=
  (.conj cData7915 cData7919)

def cData7921 : TypedFormula cData6890 :=
  (.conj cData7911 cData7920)

def cData7922 : List Ty :=
  [cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7923 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7924 : TypedTerm cData7923 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7925 : TypedTerm cData7923 cData11 :=
  (.snd cData7924)

def cData7926 : TypedTerm cData7923 cData10 :=
  (.snd cData7925)

def cData7927 : TypedTerm cData7923 cData9 :=
  (.snd cData7926)

def cData7928 : TypedTerm cData7923 cData8 :=
  (.bound (.succ .zero))

def cData7929 : TypedTerm cData7923 cData6 :=
  (.app cData7927 cData7928)

def cData7930 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7931 : TypedTerm cData7930 cData16 :=
  (.bound (.succ .zero))

def cData7932 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData7933 : TypedTerm cData7932 cData15 :=
  (.bound .zero)

def cData7934 : TypedTerm cData7932 cData4 :=
  (.fst cData7933)

def cData7935 : TypedTerm cData7932 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData7936 : TypedTerm cData7932 cData4 :=
  .one

def cData7937 : TypedTerm cData7932 cData5 :=
  (.bound (.succ .zero))

def cData7938 : TypedTerm cData7932 cData4 :=
  (.fst cData7937)

def cData7939 : TypedTerm cData7932 cData5 :=
  (.snd cData7933)

def cData7940 : TypedTerm cData7932 cData4 :=
  (.fst cData7939)

def cData7941 : TypedTerm cData7932 cData4 :=
  (.star cData7940)

def cData7942 : TypedTerm cData7932 cData4 :=
  (.mul cData7938 cData7941)

def cData7943 : TypedTerm cData7932 cData4 :=
  (.snd cData7937)

def cData7944 : TypedTerm cData7932 cData4 :=
  (.snd cData7939)

def cData7945 : TypedTerm cData7932 cData4 :=
  (.star cData7944)

def cData7946 : TypedTerm cData7932 cData4 :=
  (.mul cData7943 cData7945)

def cData7947 : TypedTerm cData7932 cData4 :=
  (.add cData7942 cData7946)

def cData7948 : TypedTerm cData7932 cData4 :=
  (.add cData7936 cData7947)

def cData7949 : TypedTerm cData7932 cData4 :=
  (.mul cData7948 cData7948)

def cData7950 : TypedTerm cData7932 cData4 :=
  (.mul cData7949 cData7948)

def cData7951 : TypedTerm cData7932 cData4 :=
  (.neg cData7947)

def cData7952 : TypedTerm cData7932 cData4 :=
  (.add cData7936 cData7951)

def cData7953 : TypedTerm cData7932 cData4 :=
  (.mul cData7952 cData7952)

def cData7954 : TypedTerm cData7932 cData4 :=
  (.mul cData7953 cData7952)

def cData7955 : TypedTerm cData7932 cData4 :=
  (.inv cData7954)

def cData7956 : TypedTerm cData7932 cData4 :=
  (.ite cData7935 cData7950 cData7955)

def cData7957 : TypedTerm cData7932 cData4 :=
  (.mul cData7934 cData7956)

def cData7958 : TypedTerm cData7930 cData4 :=
  (.sum cData7931 cData7957)

def cData7959 : TypedTerm cData7923 cData6 :=
  (.lam cData7958)

def cData7960 : TypedFormula cData7923 :=
  (.eq cData7929 cData7959)

def cData7961 : TypedFormula cData7922 :=
  (.ex cData16 cData7960)

def cData7962 : TypedFormula cData6890 :=
  (.all cData8 cData7961)

def cData7963 : TypedTerm cData6890 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData7964 : TypedTerm cData6890 cData11 :=
  (.snd cData7963)

def cData7965 : TypedTerm cData6890 cData10 :=
  (.snd cData7964)

def cData7966 : TypedTerm cData6890 cData5 :=
  (.fst cData7965)

def cData7967 : TypedTerm cData6890 cData4 :=
  (.fst cData7966)

def cData7968 : TypedTerm cData6890 cData4 :=
  (.star cData7967)

def cData7969 : TypedTerm cData6890 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData7970 : TypedTerm cData6890 cData4 :=
  (.fst cData7969)

def cData7971 : TypedTerm cData6890 cData4 :=
  (.mul cData7968 cData7970)

def cData7972 : TypedTerm cData6890 cData4 :=
  (.snd cData7966)

def cData7973 : TypedTerm cData6890 cData4 :=
  (.star cData7972)

def cData7974 : TypedTerm cData6890 cData4 :=
  (.snd cData7969)

def cData7975 : TypedTerm cData6890 cData4 :=
  (.mul cData7973 cData7974)

def cData7976 : TypedTerm cData6890 cData4 :=
  (.add cData7971 cData7975)

def cData7977 : TypedFormula cData6890 :=
  (.eq cData7976 cData7876)

def cData7978 : TypedTerm cData6890 cData4 :=
  (.mul cData7967 cData7974)

def cData7979 : TypedTerm cData6890 cData4 :=
  (.mul cData7972 cData7970)

def cData7980 : TypedTerm cData6890 cData4 :=
  (.neg cData7979)

def cData7981 : TypedTerm cData6890 cData4 :=
  (.add cData7978 cData7980)

def cData7982 : TypedTerm cData6890 cData4 :=
  (.fst cData7964)

def cData7983 : TypedFormula cData6890 :=
  (.eq cData7981 cData7982)

def cData7984 : TypedFormula cData6890 :=
  (.conj cData7977 cData7983)

def cData7985 : TypedTerm cData6891 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData7986 : TypedTerm cData6891 cData11 :=
  (.snd cData7985)

def cData7987 : TypedTerm cData6891 cData10 :=
  (.snd cData7986)

def cData7988 : TypedTerm cData6891 cData5 :=
  (.fst cData7987)

def cData7989 : TypedTerm cData6891 cData4 :=
  (.fst cData7988)

def cData7990 : TypedTerm cData6891 cData4 :=
  (.star cData7989)

def cData7991 : TypedTerm cData6891 cData5 :=
  (.bound .zero)

def cData7992 : TypedTerm cData6891 cData4 :=
  (.fst cData7991)

def cData7993 : TypedTerm cData6891 cData4 :=
  (.mul cData7990 cData7992)

def cData7994 : TypedTerm cData6891 cData4 :=
  (.snd cData7988)

def cData7995 : TypedTerm cData6891 cData4 :=
  (.star cData7994)

def cData7996 : TypedTerm cData6891 cData4 :=
  (.snd cData7991)

def cData7997 : TypedTerm cData6891 cData4 :=
  (.mul cData7995 cData7996)

def cData7998 : TypedTerm cData6891 cData4 :=
  (.add cData7993 cData7997)

def cData7999 : TypedTerm cData6891 cData4 :=
  .zero

def cData8000 : TypedFormula cData6891 :=
  (.eq cData7998 cData7999)

def cData8001 : TypedTerm cData6891 cData4 :=
  (.mul cData7989 cData7996)

def cData8002 : TypedTerm cData6891 cData4 :=
  (.mul cData7994 cData7992)

def cData8003 : TypedTerm cData6891 cData4 :=
  (.neg cData8002)

def cData8004 : TypedTerm cData6891 cData4 :=
  (.add cData8001 cData8003)

def cData8005 : TypedTerm cData6891 cData4 :=
  (.fst cData7986)

def cData8006 : TypedFormula cData6891 :=
  (.eq cData8004 cData8005)

def cData8007 : TypedFormula cData6891 :=
  (.conj cData8000 cData8006)

def cData8008 : TypedTerm cData6891 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData8009 : TypedFormula cData6891 :=
  (.eq cData7991 cData8008)

def cData8010 : TypedFormula cData6891 :=
  (.imp cData8007 cData8009)

def cData8011 : TypedFormula cData6890 :=
  (.all cData5 cData8010)

def cData8012 : TypedFormula cData6890 :=
  (.conj cData7984 cData8011)

def cData8013 : TypedTerm cData7923 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8014 : TypedTerm cData7923 cData11 :=
  (.snd cData8013)

def cData8015 : TypedTerm cData7923 cData10 :=
  (.snd cData8014)

def cData8016 : TypedTerm cData7923 cData9 :=
  (.snd cData8015)

def cData8017 : TypedTerm cData7923 cData6 :=
  (.app cData8016 cData7928)

def cData8018 : TypedTerm cData7932 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData8019 : TypedTerm cData7932 cData4 :=
  (.ite cData8018 cData7950 cData7955)

def cData8020 : TypedTerm cData7932 cData4 :=
  (.mul cData7934 cData8019)

def cData8021 : TypedTerm cData7930 cData4 :=
  (.sum cData7931 cData8020)

def cData8022 : TypedTerm cData7923 cData6 :=
  (.lam cData8021)

def cData8023 : TypedFormula cData7923 :=
  (.eq cData8017 cData8022)

def cData8024 : TypedFormula cData7922 :=
  (.ex cData16 cData8023)

def cData8025 : TypedFormula cData6890 :=
  (.all cData8 cData8024)

def cData8026 : TypedTerm cData6890 cData7 :=
  (.fst cData7963)

def cData8027 : TypedTerm cData7886 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8028 : TypedTerm cData7886 cData4 :=
  (.ite cData8027 cData7902 cData7907)

def cData8029 : TypedTerm cData6891 cData6 :=
  (.lam cData8028)

def cData8030 : TypedTerm cData6890 cData7 :=
  (.lam cData8029)

def cData8031 : TypedFormula cData6890 :=
  (.eq cData8026 cData8030)

def cData8032 : TypedTerm cData6890 cData4 :=
  (.star cData7982)

def cData8033 : TypedTerm cData6890 cData4 :=
  (.mul cData8032 cData7982)

def cData8034 : TypedFormula cData6890 :=
  (.eq cData8033 cData7914)

def cData8035 : TypedTerm cData6890 cData4 :=
  (.mul cData7968 cData7967)

def cData8036 : TypedTerm cData6890 cData4 :=
  (.mul cData7973 cData7972)

def cData8037 : TypedTerm cData6890 cData4 :=
  (.add cData8035 cData8036)

def cData8038 : TypedFormula cData6890 :=
  (.eq cData8037 cData7914)

def cData8039 : TypedFormula cData6890 :=
  (.conj cData8034 cData8038)

def cData8040 : TypedFormula cData6890 :=
  (.conj cData8031 cData8039)

def cData8041 : TypedFormula cData6890 :=
  (.conj cData8025 cData8040)

def cData8042 : List (TypedFormula cData6890) :=
  [cData7864, cData7884, cData7921, cData7962, cData8012, cData8041]

def cData8043 : TypedTerm cData6891 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8044 : TypedTerm cData6891 cData11 :=
  (.snd cData8043)

def cData8045 : TypedTerm cData6891 cData10 :=
  (.snd cData8044)

def cData8046 : TypedTerm cData6891 cData9 :=
  (.snd cData8045)

def cData8047 : TypedTerm cData6891 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData8048 : TypedTerm cData6891 cData6 :=
  (.app cData8046 cData8047)

def cData8049 : TypedTerm cData7886 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData8050 : List Ty :=
  [cData15, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8051 : TypedTerm cData8050 cData15 :=
  (.bound .zero)

def cData8052 : TypedTerm cData8050 cData4 :=
  (.fst cData8051)

def cData8053 : TypedTerm cData8050 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData8054 : TypedTerm cData8050 cData4 :=
  .one

def cData8055 : TypedTerm cData8050 cData5 :=
  (.bound (.succ .zero))

def cData8056 : TypedTerm cData8050 cData4 :=
  (.fst cData8055)

def cData8057 : TypedTerm cData8050 cData5 :=
  (.snd cData8051)

def cData8058 : TypedTerm cData8050 cData4 :=
  (.fst cData8057)

def cData8059 : TypedTerm cData8050 cData4 :=
  (.star cData8058)

def cData8060 : TypedTerm cData8050 cData4 :=
  (.mul cData8056 cData8059)

def cData8061 : TypedTerm cData8050 cData4 :=
  (.snd cData8055)

def cData8062 : TypedTerm cData8050 cData4 :=
  (.snd cData8057)

def cData8063 : TypedTerm cData8050 cData4 :=
  (.star cData8062)

def cData8064 : TypedTerm cData8050 cData4 :=
  (.mul cData8061 cData8063)

def cData8065 : TypedTerm cData8050 cData4 :=
  (.add cData8060 cData8064)

def cData8066 : TypedTerm cData8050 cData4 :=
  (.add cData8054 cData8065)

def cData8067 : TypedTerm cData8050 cData4 :=
  (.mul cData8066 cData8066)

def cData8068 : TypedTerm cData8050 cData4 :=
  (.mul cData8067 cData8066)

def cData8069 : TypedTerm cData8050 cData4 :=
  (.neg cData8065)

def cData8070 : TypedTerm cData8050 cData4 :=
  (.add cData8054 cData8069)

def cData8071 : TypedTerm cData8050 cData4 :=
  (.mul cData8070 cData8070)

def cData8072 : TypedTerm cData8050 cData4 :=
  (.mul cData8071 cData8070)

def cData8073 : TypedTerm cData8050 cData4 :=
  (.inv cData8072)

def cData8074 : TypedTerm cData8050 cData4 :=
  (.ite cData8053 cData8068 cData8073)

def cData8075 : TypedTerm cData8050 cData4 :=
  (.mul cData8052 cData8074)

def cData8076 : TypedTerm cData7886 cData4 :=
  (.sum cData8049 cData8075)

def cData8077 : TypedTerm cData6891 cData6 :=
  (.lam cData8076)

def cData8078 : TypedFormula cData6891 :=
  (.eq cData8048 cData8077)

def cData8079 : TypedTerm cData6891 cData5 :=
  (.fst cData8045)

def cData8080 : TypedTerm cData6891 cData4 :=
  (.fst cData8079)

def cData8081 : TypedTerm cData6891 cData4 :=
  (.star cData8080)

def cData8082 : TypedTerm cData6891 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8083 : TypedTerm cData6891 cData4 :=
  (.fst cData8082)

def cData8084 : TypedTerm cData6891 cData4 :=
  (.mul cData8081 cData8083)

def cData8085 : TypedTerm cData6891 cData4 :=
  (.snd cData8079)

def cData8086 : TypedTerm cData6891 cData4 :=
  (.star cData8085)

def cData8087 : TypedTerm cData6891 cData4 :=
  (.snd cData8082)

def cData8088 : TypedTerm cData6891 cData4 :=
  (.mul cData8086 cData8087)

def cData8089 : TypedTerm cData6891 cData4 :=
  (.add cData8084 cData8088)

def cData8090 : TypedFormula cData6891 :=
  (.eq cData8089 cData7999)

def cData8091 : TypedTerm cData6891 cData4 :=
  (.mul cData8080 cData8087)

def cData8092 : TypedTerm cData6891 cData4 :=
  (.mul cData8085 cData8083)

def cData8093 : TypedTerm cData6891 cData4 :=
  (.neg cData8092)

def cData8094 : TypedTerm cData6891 cData4 :=
  (.add cData8091 cData8093)

def cData8095 : TypedTerm cData6891 cData4 :=
  (.fst cData8044)

def cData8096 : TypedFormula cData6891 :=
  (.eq cData8094 cData8095)

def cData8097 : TypedFormula cData6891 :=
  (.conj cData8090 cData8096)

def cData8098 : TypedTerm cData6891 cData7 :=
  (.fst cData8043)

def cData8099 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8100 : TypedTerm cData8099 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData8101 : TypedTerm cData8099 cData4 :=
  .one

def cData8102 : TypedTerm cData8099 cData5 :=
  (.bound (.succ .zero))

def cData8103 : TypedTerm cData8099 cData4 :=
  (.fst cData8102)

def cData8104 : TypedTerm cData8099 cData5 :=
  (.bound .zero)

def cData8105 : TypedTerm cData8099 cData4 :=
  (.fst cData8104)

def cData8106 : TypedTerm cData8099 cData4 :=
  (.star cData8105)

def cData8107 : TypedTerm cData8099 cData4 :=
  (.mul cData8103 cData8106)

def cData8108 : TypedTerm cData8099 cData4 :=
  (.snd cData8102)

def cData8109 : TypedTerm cData8099 cData4 :=
  (.snd cData8104)

def cData8110 : TypedTerm cData8099 cData4 :=
  (.star cData8109)

def cData8111 : TypedTerm cData8099 cData4 :=
  (.mul cData8108 cData8110)

def cData8112 : TypedTerm cData8099 cData4 :=
  (.add cData8107 cData8111)

def cData8113 : TypedTerm cData8099 cData4 :=
  (.add cData8101 cData8112)

def cData8114 : TypedTerm cData8099 cData4 :=
  (.mul cData8113 cData8113)

def cData8115 : TypedTerm cData8099 cData4 :=
  (.mul cData8114 cData8113)

def cData8116 : TypedTerm cData8099 cData4 :=
  (.neg cData8112)

def cData8117 : TypedTerm cData8099 cData4 :=
  (.add cData8101 cData8116)

def cData8118 : TypedTerm cData8099 cData4 :=
  (.mul cData8117 cData8117)

def cData8119 : TypedTerm cData8099 cData4 :=
  (.mul cData8118 cData8117)

def cData8120 : TypedTerm cData8099 cData4 :=
  (.inv cData8119)

def cData8121 : TypedTerm cData8099 cData4 :=
  (.ite cData8100 cData8115 cData8120)

def cData8122 : TypedTerm cData7886 cData6 :=
  (.lam cData8121)

def cData8123 : TypedTerm cData6891 cData7 :=
  (.lam cData8122)

def cData8124 : TypedFormula cData6891 :=
  (.eq cData8098 cData8123)

def cData8125 : TypedTerm cData6891 cData4 :=
  (.star cData8095)

def cData8126 : TypedTerm cData6891 cData4 :=
  (.mul cData8125 cData8095)

def cData8127 : TypedTerm cData6891 cData4 :=
  .one

def cData8128 : TypedFormula cData6891 :=
  (.eq cData8126 cData8127)

def cData8129 : TypedTerm cData6891 cData4 :=
  (.mul cData8081 cData8080)

def cData8130 : TypedTerm cData6891 cData4 :=
  (.mul cData8086 cData8085)

def cData8131 : TypedTerm cData6891 cData4 :=
  (.add cData8129 cData8130)

def cData8132 : TypedFormula cData6891 :=
  (.eq cData8131 cData8127)

def cData8133 : TypedFormula cData6891 :=
  (.conj cData8128 cData8132)

def cData8134 : TypedFormula cData6891 :=
  (.conj cData8124 cData8133)

def cData8135 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8136 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8137 : TypedTerm cData8136 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData8138 : TypedTerm cData8136 cData11 :=
  (.snd cData8137)

def cData8139 : TypedTerm cData8136 cData10 :=
  (.snd cData8138)

def cData8140 : TypedTerm cData8136 cData9 :=
  (.snd cData8139)

def cData8141 : TypedTerm cData8136 cData8 :=
  (.bound (.succ .zero))

def cData8142 : TypedTerm cData8136 cData6 :=
  (.app cData8140 cData8141)

def cData8143 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8144 : TypedTerm cData8143 cData16 :=
  (.bound (.succ .zero))

def cData8145 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8146 : TypedTerm cData8145 cData15 :=
  (.bound .zero)

def cData8147 : TypedTerm cData8145 cData4 :=
  (.fst cData8146)

def cData8148 : TypedTerm cData8145 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8149 : TypedTerm cData8145 cData4 :=
  .one

def cData8150 : TypedTerm cData8145 cData5 :=
  (.bound (.succ .zero))

def cData8151 : TypedTerm cData8145 cData4 :=
  (.fst cData8150)

def cData8152 : TypedTerm cData8145 cData5 :=
  (.snd cData8146)

def cData8153 : TypedTerm cData8145 cData4 :=
  (.fst cData8152)

def cData8154 : TypedTerm cData8145 cData4 :=
  (.star cData8153)

def cData8155 : TypedTerm cData8145 cData4 :=
  (.mul cData8151 cData8154)

def cData8156 : TypedTerm cData8145 cData4 :=
  (.snd cData8150)

def cData8157 : TypedTerm cData8145 cData4 :=
  (.snd cData8152)

def cData8158 : TypedTerm cData8145 cData4 :=
  (.star cData8157)

def cData8159 : TypedTerm cData8145 cData4 :=
  (.mul cData8156 cData8158)

def cData8160 : TypedTerm cData8145 cData4 :=
  (.add cData8155 cData8159)

def cData8161 : TypedTerm cData8145 cData4 :=
  (.add cData8149 cData8160)

def cData8162 : TypedTerm cData8145 cData4 :=
  (.mul cData8161 cData8161)

def cData8163 : TypedTerm cData8145 cData4 :=
  (.mul cData8162 cData8161)

def cData8164 : TypedTerm cData8145 cData4 :=
  (.neg cData8160)

def cData8165 : TypedTerm cData8145 cData4 :=
  (.add cData8149 cData8164)

def cData8166 : TypedTerm cData8145 cData4 :=
  (.mul cData8165 cData8165)

def cData8167 : TypedTerm cData8145 cData4 :=
  (.mul cData8166 cData8165)

def cData8168 : TypedTerm cData8145 cData4 :=
  (.inv cData8167)

def cData8169 : TypedTerm cData8145 cData4 :=
  (.ite cData8148 cData8163 cData8168)

def cData8170 : TypedTerm cData8145 cData4 :=
  (.mul cData8147 cData8169)

def cData8171 : TypedTerm cData8143 cData4 :=
  (.sum cData8144 cData8170)

def cData8172 : TypedTerm cData8136 cData6 :=
  (.lam cData8171)

def cData8173 : TypedFormula cData8136 :=
  (.eq cData8142 cData8172)

def cData8174 : TypedFormula cData8135 :=
  (.ex cData16 cData8173)

def cData8175 : TypedFormula cData6891 :=
  (.all cData8 cData8174)

def cData8176 : TypedTerm cData6891 cData4 :=
  (.fst cData8008)

def cData8177 : TypedTerm cData6891 cData4 :=
  (.mul cData7990 cData8176)

def cData8178 : TypedTerm cData6891 cData4 :=
  (.snd cData8008)

def cData8179 : TypedTerm cData6891 cData4 :=
  (.mul cData7995 cData8178)

def cData8180 : TypedTerm cData6891 cData4 :=
  (.add cData8177 cData8179)

def cData8181 : TypedFormula cData6891 :=
  (.eq cData8180 cData7999)

def cData8182 : TypedTerm cData6891 cData4 :=
  (.mul cData7989 cData8178)

def cData8183 : TypedTerm cData6891 cData4 :=
  (.mul cData7994 cData8176)

def cData8184 : TypedTerm cData6891 cData4 :=
  (.neg cData8183)

def cData8185 : TypedTerm cData6891 cData4 :=
  (.add cData8182 cData8184)

def cData8186 : TypedFormula cData6891 :=
  (.eq cData8185 cData8005)

def cData8187 : TypedFormula cData6891 :=
  (.conj cData8181 cData8186)

def cData8188 : TypedTerm cData7886 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8189 : TypedTerm cData7886 cData11 :=
  (.snd cData8188)

def cData8190 : TypedTerm cData7886 cData10 :=
  (.snd cData8189)

def cData8191 : TypedTerm cData7886 cData5 :=
  (.fst cData8190)

def cData8192 : TypedTerm cData7886 cData4 :=
  (.fst cData8191)

def cData8193 : TypedTerm cData7886 cData4 :=
  (.star cData8192)

def cData8194 : TypedTerm cData7886 cData4 :=
  (.mul cData8193 cData7892)

def cData8195 : TypedTerm cData7886 cData4 :=
  (.snd cData8191)

def cData8196 : TypedTerm cData7886 cData4 :=
  (.star cData8195)

def cData8197 : TypedTerm cData7886 cData4 :=
  (.mul cData8196 cData7896)

def cData8198 : TypedTerm cData7886 cData4 :=
  (.add cData8194 cData8197)

def cData8199 : TypedTerm cData7886 cData4 :=
  .zero

def cData8200 : TypedFormula cData7886 :=
  (.eq cData8198 cData8199)

def cData8201 : TypedTerm cData7886 cData4 :=
  (.mul cData8192 cData7896)

def cData8202 : TypedTerm cData7886 cData4 :=
  (.mul cData8195 cData7892)

def cData8203 : TypedTerm cData7886 cData4 :=
  (.neg cData8202)

def cData8204 : TypedTerm cData7886 cData4 :=
  (.add cData8201 cData8203)

def cData8205 : TypedTerm cData7886 cData4 :=
  (.fst cData8189)

def cData8206 : TypedFormula cData7886 :=
  (.eq cData8204 cData8205)

def cData8207 : TypedFormula cData7886 :=
  (.conj cData8200 cData8206)

def cData8208 : TypedTerm cData7886 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData8209 : TypedFormula cData7886 :=
  (.eq cData7891 cData8208)

def cData8210 : TypedFormula cData7886 :=
  (.imp cData8207 cData8209)

def cData8211 : TypedFormula cData6891 :=
  (.all cData5 cData8210)

def cData8212 : TypedFormula cData6891 :=
  (.conj cData8187 cData8211)

def cData8213 : TypedTerm cData8136 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8214 : TypedTerm cData8136 cData11 :=
  (.snd cData8213)

def cData8215 : TypedTerm cData8136 cData10 :=
  (.snd cData8214)

def cData8216 : TypedTerm cData8136 cData9 :=
  (.snd cData8215)

def cData8217 : TypedTerm cData8136 cData6 :=
  (.app cData8216 cData8141)

def cData8218 : TypedTerm cData8145 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData8219 : TypedTerm cData8145 cData4 :=
  (.ite cData8218 cData8163 cData8168)

def cData8220 : TypedTerm cData8145 cData4 :=
  (.mul cData8147 cData8219)

def cData8221 : TypedTerm cData8143 cData4 :=
  (.sum cData8144 cData8220)

def cData8222 : TypedTerm cData8136 cData6 :=
  (.lam cData8221)

def cData8223 : TypedFormula cData8136 :=
  (.eq cData8217 cData8222)

def cData8224 : TypedFormula cData8135 :=
  (.ex cData16 cData8223)

def cData8225 : TypedFormula cData6891 :=
  (.all cData8 cData8224)

def cData8226 : TypedTerm cData6891 cData7 :=
  (.fst cData7985)

def cData8227 : TypedTerm cData8099 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData8228 : TypedTerm cData8099 cData4 :=
  (.ite cData8227 cData8115 cData8120)

def cData8229 : TypedTerm cData7886 cData6 :=
  (.lam cData8228)

def cData8230 : TypedTerm cData6891 cData7 :=
  (.lam cData8229)

def cData8231 : TypedFormula cData6891 :=
  (.eq cData8226 cData8230)

def cData8232 : TypedTerm cData6891 cData4 :=
  (.star cData8005)

def cData8233 : TypedTerm cData6891 cData4 :=
  (.mul cData8232 cData8005)

def cData8234 : TypedFormula cData6891 :=
  (.eq cData8233 cData8127)

def cData8235 : TypedTerm cData6891 cData4 :=
  (.mul cData7990 cData7989)

def cData8236 : TypedTerm cData6891 cData4 :=
  (.mul cData7995 cData7994)

def cData8237 : TypedTerm cData6891 cData4 :=
  (.add cData8235 cData8236)

def cData8238 : TypedFormula cData6891 :=
  (.eq cData8237 cData8127)

def cData8239 : TypedFormula cData6891 :=
  (.conj cData8234 cData8238)

def cData8240 : TypedFormula cData6891 :=
  (.conj cData8231 cData8239)

def cData8241 : TypedFormula cData6891 :=
  (.conj cData8225 cData8240)

def cData8242 : List (TypedFormula cData6891) :=
  [cData8078, cData8097, cData8134, cData8175, cData8212, cData8241]

def cData8243 : TypedTerm cData6892 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData8244 : TypedTerm cData6892 cData11 :=
  (.snd cData8243)

def cData8245 : TypedTerm cData6892 cData10 :=
  (.snd cData8244)

def cData8246 : TypedTerm cData6892 cData9 :=
  (.snd cData8245)

def cData8247 : TypedTerm cData6892 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8248 : TypedTerm cData6892 cData6 :=
  (.app cData8246 cData8247)

def cData8249 : List Ty :=
  [cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8250 : TypedTerm cData8249 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8251 : List Ty :=
  [cData15, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8252 : TypedTerm cData8251 cData15 :=
  (.bound .zero)

def cData8253 : TypedTerm cData8251 cData4 :=
  (.fst cData8252)

def cData8254 : TypedTerm cData8251 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8255 : TypedTerm cData8251 cData4 :=
  .one

def cData8256 : TypedTerm cData8251 cData5 :=
  (.bound (.succ .zero))

def cData8257 : TypedTerm cData8251 cData4 :=
  (.fst cData8256)

def cData8258 : TypedTerm cData8251 cData5 :=
  (.snd cData8252)

def cData8259 : TypedTerm cData8251 cData4 :=
  (.fst cData8258)

def cData8260 : TypedTerm cData8251 cData4 :=
  (.star cData8259)

def cData8261 : TypedTerm cData8251 cData4 :=
  (.mul cData8257 cData8260)

def cData8262 : TypedTerm cData8251 cData4 :=
  (.snd cData8256)

def cData8263 : TypedTerm cData8251 cData4 :=
  (.snd cData8258)

def cData8264 : TypedTerm cData8251 cData4 :=
  (.star cData8263)

def cData8265 : TypedTerm cData8251 cData4 :=
  (.mul cData8262 cData8264)

def cData8266 : TypedTerm cData8251 cData4 :=
  (.add cData8261 cData8265)

def cData8267 : TypedTerm cData8251 cData4 :=
  (.add cData8255 cData8266)

def cData8268 : TypedTerm cData8251 cData4 :=
  (.mul cData8267 cData8267)

def cData8269 : TypedTerm cData8251 cData4 :=
  (.mul cData8268 cData8267)

def cData8270 : TypedTerm cData8251 cData4 :=
  (.neg cData8266)

def cData8271 : TypedTerm cData8251 cData4 :=
  (.add cData8255 cData8270)

def cData8272 : TypedTerm cData8251 cData4 :=
  (.mul cData8271 cData8271)

def cData8273 : TypedTerm cData8251 cData4 :=
  (.mul cData8272 cData8271)

def cData8274 : TypedTerm cData8251 cData4 :=
  (.inv cData8273)

def cData8275 : TypedTerm cData8251 cData4 :=
  (.ite cData8254 cData8269 cData8274)

def cData8276 : TypedTerm cData8251 cData4 :=
  (.mul cData8253 cData8275)

def cData8277 : TypedTerm cData8249 cData4 :=
  (.sum cData8250 cData8276)

def cData8278 : TypedTerm cData6892 cData6 :=
  (.lam cData8277)

def cData8279 : TypedFormula cData6892 :=
  (.eq cData8248 cData8278)

def cData8280 : TypedTerm cData6892 cData5 :=
  (.fst cData8245)

def cData8281 : TypedTerm cData6892 cData4 :=
  (.fst cData8280)

def cData8282 : TypedTerm cData6892 cData4 :=
  (.star cData8281)

def cData8283 : TypedTerm cData6892 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8284 : TypedTerm cData6892 cData4 :=
  (.fst cData8283)

def cData8285 : TypedTerm cData6892 cData4 :=
  (.mul cData8282 cData8284)

def cData8286 : TypedTerm cData6892 cData4 :=
  (.snd cData8280)

def cData8287 : TypedTerm cData6892 cData4 :=
  (.star cData8286)

def cData8288 : TypedTerm cData6892 cData4 :=
  (.snd cData8283)

def cData8289 : TypedTerm cData6892 cData4 :=
  (.mul cData8287 cData8288)

def cData8290 : TypedTerm cData6892 cData4 :=
  (.add cData8285 cData8289)

def cData8291 : TypedTerm cData6892 cData4 :=
  .zero

def cData8292 : TypedFormula cData6892 :=
  (.eq cData8290 cData8291)

def cData8293 : TypedTerm cData6892 cData4 :=
  (.mul cData8281 cData8288)

def cData8294 : TypedTerm cData6892 cData4 :=
  (.mul cData8286 cData8284)

def cData8295 : TypedTerm cData6892 cData4 :=
  (.neg cData8294)

def cData8296 : TypedTerm cData6892 cData4 :=
  (.add cData8293 cData8295)

def cData8297 : TypedTerm cData6892 cData4 :=
  (.fst cData8244)

def cData8298 : TypedFormula cData6892 :=
  (.eq cData8296 cData8297)

def cData8299 : TypedFormula cData6892 :=
  (.conj cData8292 cData8298)

def cData8300 : TypedTerm cData6892 cData7 :=
  (.fst cData8243)

def cData8301 : List Ty :=
  [cData5, cData5, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8302 : TypedTerm cData8301 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8303 : TypedTerm cData8301 cData4 :=
  .one

def cData8304 : TypedTerm cData8301 cData5 :=
  (.bound (.succ .zero))

def cData8305 : TypedTerm cData8301 cData4 :=
  (.fst cData8304)

def cData8306 : TypedTerm cData8301 cData5 :=
  (.bound .zero)

def cData8307 : TypedTerm cData8301 cData4 :=
  (.fst cData8306)

def cData8308 : TypedTerm cData8301 cData4 :=
  (.star cData8307)

def cData8309 : TypedTerm cData8301 cData4 :=
  (.mul cData8305 cData8308)

def cData8310 : TypedTerm cData8301 cData4 :=
  (.snd cData8304)

def cData8311 : TypedTerm cData8301 cData4 :=
  (.snd cData8306)

def cData8312 : TypedTerm cData8301 cData4 :=
  (.star cData8311)

def cData8313 : TypedTerm cData8301 cData4 :=
  (.mul cData8310 cData8312)

def cData8314 : TypedTerm cData8301 cData4 :=
  (.add cData8309 cData8313)

def cData8315 : TypedTerm cData8301 cData4 :=
  (.add cData8303 cData8314)

def cData8316 : TypedTerm cData8301 cData4 :=
  (.mul cData8315 cData8315)

def cData8317 : TypedTerm cData8301 cData4 :=
  (.mul cData8316 cData8315)

def cData8318 : TypedTerm cData8301 cData4 :=
  (.neg cData8314)

def cData8319 : TypedTerm cData8301 cData4 :=
  (.add cData8303 cData8318)

def cData8320 : TypedTerm cData8301 cData4 :=
  (.mul cData8319 cData8319)

def cData8321 : TypedTerm cData8301 cData4 :=
  (.mul cData8320 cData8319)

def cData8322 : TypedTerm cData8301 cData4 :=
  (.inv cData8321)

def cData8323 : TypedTerm cData8301 cData4 :=
  (.ite cData8302 cData8317 cData8322)

def cData8324 : TypedTerm cData8249 cData6 :=
  (.lam cData8323)

def cData8325 : TypedTerm cData6892 cData7 :=
  (.lam cData8324)

def cData8326 : TypedFormula cData6892 :=
  (.eq cData8300 cData8325)

def cData8327 : TypedTerm cData6892 cData4 :=
  (.star cData8297)

def cData8328 : TypedTerm cData6892 cData4 :=
  (.mul cData8327 cData8297)

def cData8329 : TypedTerm cData6892 cData4 :=
  .one

def cData8330 : TypedFormula cData6892 :=
  (.eq cData8328 cData8329)

def cData8331 : TypedTerm cData6892 cData4 :=
  (.mul cData8282 cData8281)

def cData8332 : TypedTerm cData6892 cData4 :=
  (.mul cData8287 cData8286)

def cData8333 : TypedTerm cData6892 cData4 :=
  (.add cData8331 cData8332)

def cData8334 : TypedFormula cData6892 :=
  (.eq cData8333 cData8329)

def cData8335 : TypedFormula cData6892 :=
  (.conj cData8330 cData8334)

def cData8336 : TypedFormula cData6892 :=
  (.conj cData8326 cData8335)

def cData8337 : List Ty :=
  [cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8338 : List Ty :=
  [cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8339 : TypedTerm cData8338 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData8340 : TypedTerm cData8338 cData11 :=
  (.snd cData8339)

def cData8341 : TypedTerm cData8338 cData10 :=
  (.snd cData8340)

def cData8342 : TypedTerm cData8338 cData9 :=
  (.snd cData8341)

def cData8343 : TypedTerm cData8338 cData8 :=
  (.bound (.succ .zero))

def cData8344 : TypedTerm cData8338 cData6 :=
  (.app cData8342 cData8343)

def cData8345 : List Ty :=
  [cData5, cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8346 : TypedTerm cData8345 cData16 :=
  (.bound (.succ .zero))

def cData8347 : List Ty :=
  [cData15, cData5, cData16, cData8, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8348 : TypedTerm cData8347 cData15 :=
  (.bound .zero)

def cData8349 : TypedTerm cData8347 cData4 :=
  (.fst cData8348)

def cData8350 : TypedTerm cData8347 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData8351 : TypedTerm cData8347 cData4 :=
  .one

def cData8352 : TypedTerm cData8347 cData5 :=
  (.bound (.succ .zero))

def cData8353 : TypedTerm cData8347 cData4 :=
  (.fst cData8352)

def cData8354 : TypedTerm cData8347 cData5 :=
  (.snd cData8348)

def cData8355 : TypedTerm cData8347 cData4 :=
  (.fst cData8354)

def cData8356 : TypedTerm cData8347 cData4 :=
  (.star cData8355)

def cData8357 : TypedTerm cData8347 cData4 :=
  (.mul cData8353 cData8356)

def cData8358 : TypedTerm cData8347 cData4 :=
  (.snd cData8352)

def cData8359 : TypedTerm cData8347 cData4 :=
  (.snd cData8354)

def cData8360 : TypedTerm cData8347 cData4 :=
  (.star cData8359)

def cData8361 : TypedTerm cData8347 cData4 :=
  (.mul cData8358 cData8360)

def cData8362 : TypedTerm cData8347 cData4 :=
  (.add cData8357 cData8361)

def cData8363 : TypedTerm cData8347 cData4 :=
  (.add cData8351 cData8362)

def cData8364 : TypedTerm cData8347 cData4 :=
  (.mul cData8363 cData8363)

def cData8365 : TypedTerm cData8347 cData4 :=
  (.mul cData8364 cData8363)

def cData8366 : TypedTerm cData8347 cData4 :=
  (.neg cData8362)

def cData8367 : TypedTerm cData8347 cData4 :=
  (.add cData8351 cData8366)

def cData8368 : TypedTerm cData8347 cData4 :=
  (.mul cData8367 cData8367)

def cData8369 : TypedTerm cData8347 cData4 :=
  (.mul cData8368 cData8367)

def cData8370 : TypedTerm cData8347 cData4 :=
  (.inv cData8369)

def cData8371 : TypedTerm cData8347 cData4 :=
  (.ite cData8350 cData8365 cData8370)

def cData8372 : TypedTerm cData8347 cData4 :=
  (.mul cData8349 cData8371)

def cData8373 : TypedTerm cData8345 cData4 :=
  (.sum cData8346 cData8372)

def cData8374 : TypedTerm cData8338 cData6 :=
  (.lam cData8373)

def cData8375 : TypedFormula cData8338 :=
  (.eq cData8344 cData8374)

def cData8376 : TypedFormula cData8337 :=
  (.ex cData16 cData8375)

def cData8377 : TypedFormula cData6892 :=
  (.all cData8 cData8376)

def cData8378 : TypedTerm cData6892 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8379 : TypedTerm cData6892 cData11 :=
  (.snd cData8378)

def cData8380 : TypedTerm cData6892 cData10 :=
  (.snd cData8379)

def cData8381 : TypedTerm cData6892 cData5 :=
  (.fst cData8380)

def cData8382 : TypedTerm cData6892 cData4 :=
  (.fst cData8381)

def cData8383 : TypedTerm cData6892 cData4 :=
  (.star cData8382)

def cData8384 : TypedTerm cData6892 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData8385 : TypedTerm cData6892 cData4 :=
  (.fst cData8384)

def cData8386 : TypedTerm cData6892 cData4 :=
  (.mul cData8383 cData8385)

def cData8387 : TypedTerm cData6892 cData4 :=
  (.snd cData8381)

def cData8388 : TypedTerm cData6892 cData4 :=
  (.star cData8387)

def cData8389 : TypedTerm cData6892 cData4 :=
  (.snd cData8384)

def cData8390 : TypedTerm cData6892 cData4 :=
  (.mul cData8388 cData8389)

def cData8391 : TypedTerm cData6892 cData4 :=
  (.add cData8386 cData8390)

def cData8392 : TypedFormula cData6892 :=
  (.eq cData8391 cData8291)

def cData8393 : TypedTerm cData6892 cData4 :=
  (.mul cData8382 cData8389)

def cData8394 : TypedTerm cData6892 cData4 :=
  (.mul cData8387 cData8385)

def cData8395 : TypedTerm cData6892 cData4 :=
  (.neg cData8394)

def cData8396 : TypedTerm cData6892 cData4 :=
  (.add cData8393 cData8395)

def cData8397 : TypedTerm cData6892 cData4 :=
  (.fst cData8379)

def cData8398 : TypedFormula cData6892 :=
  (.eq cData8396 cData8397)

def cData8399 : TypedFormula cData6892 :=
  (.conj cData8392 cData8398)

def cData8400 : TypedTerm cData8249 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8401 : TypedTerm cData8249 cData11 :=
  (.snd cData8400)

def cData8402 : TypedTerm cData8249 cData10 :=
  (.snd cData8401)

def cData8403 : TypedTerm cData8249 cData5 :=
  (.fst cData8402)

def cData8404 : TypedTerm cData8249 cData4 :=
  (.fst cData8403)

def cData8405 : TypedTerm cData8249 cData4 :=
  (.star cData8404)

def cData8406 : TypedTerm cData8249 cData5 :=
  (.bound .zero)

def cData8407 : TypedTerm cData8249 cData4 :=
  (.fst cData8406)

def cData8408 : TypedTerm cData8249 cData4 :=
  (.mul cData8405 cData8407)

def cData8409 : TypedTerm cData8249 cData4 :=
  (.snd cData8403)

def cData8410 : TypedTerm cData8249 cData4 :=
  (.star cData8409)

def cData8411 : TypedTerm cData8249 cData4 :=
  (.snd cData8406)

def cData8412 : TypedTerm cData8249 cData4 :=
  (.mul cData8410 cData8411)

def cData8413 : TypedTerm cData8249 cData4 :=
  (.add cData8408 cData8412)

def cData8414 : TypedTerm cData8249 cData4 :=
  .zero

def cData8415 : TypedFormula cData8249 :=
  (.eq cData8413 cData8414)

def cData8416 : TypedTerm cData8249 cData4 :=
  (.mul cData8404 cData8411)

def cData8417 : TypedTerm cData8249 cData4 :=
  (.mul cData8409 cData8407)

def cData8418 : TypedTerm cData8249 cData4 :=
  (.neg cData8417)

def cData8419 : TypedTerm cData8249 cData4 :=
  (.add cData8416 cData8418)

def cData8420 : TypedTerm cData8249 cData4 :=
  (.fst cData8401)

def cData8421 : TypedFormula cData8249 :=
  (.eq cData8419 cData8420)

def cData8422 : TypedFormula cData8249 :=
  (.conj cData8415 cData8421)

def cData8423 : TypedTerm cData8249 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8424 : TypedFormula cData8249 :=
  (.eq cData8406 cData8423)

def cData8425 : TypedFormula cData8249 :=
  (.imp cData8422 cData8424)

def cData8426 : TypedFormula cData6892 :=
  (.all cData5 cData8425)

def cData8427 : TypedFormula cData6892 :=
  (.conj cData8399 cData8426)

def cData8428 : TypedTerm cData8338 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData8429 : TypedTerm cData8338 cData11 :=
  (.snd cData8428)

def cData8430 : TypedTerm cData8338 cData10 :=
  (.snd cData8429)

def cData8431 : TypedTerm cData8338 cData9 :=
  (.snd cData8430)

def cData8432 : TypedTerm cData8338 cData6 :=
  (.app cData8431 cData8343)

def cData8433 : TypedTerm cData8347 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData8434 : TypedTerm cData8347 cData4 :=
  (.ite cData8433 cData8365 cData8370)

def cData8435 : TypedTerm cData8347 cData4 :=
  (.mul cData8349 cData8434)

def cData8436 : TypedTerm cData8345 cData4 :=
  (.sum cData8346 cData8435)

def cData8437 : TypedTerm cData8338 cData6 :=
  (.lam cData8436)

def cData8438 : TypedFormula cData8338 :=
  (.eq cData8432 cData8437)

def cData8439 : TypedFormula cData8337 :=
  (.ex cData16 cData8438)

def cData8440 : TypedFormula cData6892 :=
  (.all cData8 cData8439)

def cData8441 : TypedTerm cData6892 cData7 :=
  (.fst cData8378)

def cData8442 : TypedTerm cData8301 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData8443 : TypedTerm cData8301 cData4 :=
  (.ite cData8442 cData8317 cData8322)

def cData8444 : TypedTerm cData8249 cData6 :=
  (.lam cData8443)

def cData8445 : TypedTerm cData6892 cData7 :=
  (.lam cData8444)

def cData8446 : TypedFormula cData6892 :=
  (.eq cData8441 cData8445)

def cData8447 : TypedTerm cData6892 cData4 :=
  (.star cData8397)

def cData8448 : TypedTerm cData6892 cData4 :=
  (.mul cData8447 cData8397)

def cData8449 : TypedFormula cData6892 :=
  (.eq cData8448 cData8329)

def cData8450 : TypedTerm cData6892 cData4 :=
  (.mul cData8383 cData8382)

def cData8451 : TypedTerm cData6892 cData4 :=
  (.mul cData8388 cData8387)

def cData8452 : TypedTerm cData6892 cData4 :=
  (.add cData8450 cData8451)

def cData8453 : TypedFormula cData6892 :=
  (.eq cData8452 cData8329)

def cData8454 : TypedFormula cData6892 :=
  (.conj cData8449 cData8453)

def cData8455 : TypedFormula cData6892 :=
  (.conj cData8446 cData8454)

def cData8456 : TypedFormula cData6892 :=
  (.conj cData8440 cData8455)

def cData8457 : List (TypedFormula cData6892) :=
  [cData8279, cData8299, cData8336, cData8377, cData8427, cData8456]

def cData8458 : TypedTerm cData6894 cData4 :=
  (.fst cData6911)

def cData8459 : TypedTerm cData6894 cData5 :=
  (.snd cData6911)

def cData8460 : TypedTerm cData6894 cData4 :=
  (.fst cData8459)

def cData8461 : TypedTerm cData6894 cData4 :=
  (.star cData8460)

def cData8462 : TypedTerm cData6894 cData4 :=
  (.mul cData6916 cData8461)

def cData8463 : TypedTerm cData6894 cData4 :=
  (.snd cData8459)

def cData8464 : TypedTerm cData6894 cData4 :=
  (.star cData8463)

def cData8465 : TypedTerm cData6894 cData4 :=
  (.mul cData6919 cData8464)

def cData8466 : TypedTerm cData6894 cData4 :=
  (.add cData8462 cData8465)

def cData8467 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8466)

def cData8468 : TypedTerm cData6894 cData4 :=
  (.mul cData8467 cData8467)

def cData8469 : TypedTerm cData6894 cData4 :=
  (.mul cData8468 cData8467)

def cData8470 : TypedTerm cData6894 cData4 :=
  (.neg cData8466)

def cData8471 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8470)

def cData8472 : TypedTerm cData6894 cData4 :=
  (.mul cData8471 cData8471)

def cData8473 : TypedTerm cData6894 cData4 :=
  (.mul cData8472 cData8471)

def cData8474 : TypedTerm cData6894 cData4 :=
  (.inv cData8473)

def cData8475 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData8469 cData8474)

def cData8476 : TypedTerm cData6894 cData4 :=
  (.mul cData8458 cData8475)

def cData8477 : TypedTerm cData6892 cData4 :=
  (.sum cData6893 cData8476)

def cData8478 : TypedFormula cData6892 :=
  (.eq cData6933 cData8477)

def cProof54 : P :=
  (.rule (.inr (.sumMap (.prod .scalar (.prod .scalar .scalar)) (.bound 0) (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.bound 0)))))))))))))))

theorem cAccepted54 : checkTyped inferRule cData6892 cData8457 cData8478 cProof54 = true :=
  by decide +kernel

def cData8479 : TypedFormula cData6892 :=
  (.eq cData8477 cData6960)

def cData8480 : TypedFormula cData6894 :=
  (.eq cData8476 cData6959)

def cData8481 : TypedFormula cData6892 :=
  (.all cData15 cData8480)

def cData8482 : TypedFormula cData6892 :=
  (.imp cData8481 cData8479)

def cProof55 : P :=
  (.rule (.inr (.sumCongruence (.prod .scalar (.prod .scalar .scalar)) (.bound 0) (.mul (.fst (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))))))))))

theorem cAccepted55 : checkTyped inferRule cData6892 cData8457 cData8482 cProof55 = true :=
  by decide +kernel

def cData8483 : TypedTerm cData6894 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData8484 : TypedTerm cData6894 cData11 :=
  (.snd cData8483)

def cData8485 : TypedTerm cData6894 cData10 :=
  (.snd cData8484)

def cData8486 : TypedTerm cData6894 cData9 :=
  (.snd cData8485)

def cData8487 : TypedTerm cData6894 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8488 : TypedTerm cData6894 cData6 :=
  (.app cData8486 cData8487)

def cData8489 : List Ty :=
  [cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8490 : TypedTerm cData8489 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8491 : List Ty :=
  [cData15, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8492 : TypedTerm cData8491 cData15 :=
  (.bound .zero)

def cData8493 : TypedTerm cData8491 cData4 :=
  (.fst cData8492)

def cData8494 : TypedTerm cData8491 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8495 : TypedTerm cData8491 cData4 :=
  .one

def cData8496 : TypedTerm cData8491 cData5 :=
  (.bound (.succ .zero))

def cData8497 : TypedTerm cData8491 cData4 :=
  (.fst cData8496)

def cData8498 : TypedTerm cData8491 cData5 :=
  (.snd cData8492)

def cData8499 : TypedTerm cData8491 cData4 :=
  (.fst cData8498)

def cData8500 : TypedTerm cData8491 cData4 :=
  (.star cData8499)

def cData8501 : TypedTerm cData8491 cData4 :=
  (.mul cData8497 cData8500)

def cData8502 : TypedTerm cData8491 cData4 :=
  (.snd cData8496)

def cData8503 : TypedTerm cData8491 cData4 :=
  (.snd cData8498)

def cData8504 : TypedTerm cData8491 cData4 :=
  (.star cData8503)

def cData8505 : TypedTerm cData8491 cData4 :=
  (.mul cData8502 cData8504)

def cData8506 : TypedTerm cData8491 cData4 :=
  (.add cData8501 cData8505)

def cData8507 : TypedTerm cData8491 cData4 :=
  (.add cData8495 cData8506)

def cData8508 : TypedTerm cData8491 cData4 :=
  (.mul cData8507 cData8507)

def cData8509 : TypedTerm cData8491 cData4 :=
  (.mul cData8508 cData8507)

def cData8510 : TypedTerm cData8491 cData4 :=
  (.neg cData8506)

def cData8511 : TypedTerm cData8491 cData4 :=
  (.add cData8495 cData8510)

def cData8512 : TypedTerm cData8491 cData4 :=
  (.mul cData8511 cData8511)

def cData8513 : TypedTerm cData8491 cData4 :=
  (.mul cData8512 cData8511)

def cData8514 : TypedTerm cData8491 cData4 :=
  (.inv cData8513)

def cData8515 : TypedTerm cData8491 cData4 :=
  (.ite cData8494 cData8509 cData8514)

def cData8516 : TypedTerm cData8491 cData4 :=
  (.mul cData8493 cData8515)

def cData8517 : TypedTerm cData8489 cData4 :=
  (.sum cData8490 cData8516)

def cData8518 : TypedTerm cData6894 cData6 :=
  (.lam cData8517)

def cData8519 : TypedFormula cData6894 :=
  (.eq cData8488 cData8518)

def cData8520 : TypedTerm cData6894 cData5 :=
  (.fst cData8485)

def cData8521 : TypedTerm cData6894 cData4 :=
  (.fst cData8520)

def cData8522 : TypedTerm cData6894 cData4 :=
  (.star cData8521)

def cData8523 : TypedTerm cData6894 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData8524 : TypedTerm cData6894 cData4 :=
  (.fst cData8523)

def cData8525 : TypedTerm cData6894 cData4 :=
  (.mul cData8522 cData8524)

def cData8526 : TypedTerm cData6894 cData4 :=
  (.snd cData8520)

def cData8527 : TypedTerm cData6894 cData4 :=
  (.star cData8526)

def cData8528 : TypedTerm cData6894 cData4 :=
  (.snd cData8523)

def cData8529 : TypedTerm cData6894 cData4 :=
  (.mul cData8527 cData8528)

def cData8530 : TypedTerm cData6894 cData4 :=
  (.add cData8525 cData8529)

def cData8531 : TypedTerm cData6894 cData4 :=
  .zero

def cData8532 : TypedFormula cData6894 :=
  (.eq cData8530 cData8531)

def cData8533 : TypedTerm cData6894 cData4 :=
  (.mul cData8521 cData8528)

def cData8534 : TypedTerm cData6894 cData4 :=
  (.mul cData8526 cData8524)

def cData8535 : TypedTerm cData6894 cData4 :=
  (.neg cData8534)

def cData8536 : TypedTerm cData6894 cData4 :=
  (.add cData8533 cData8535)

def cData8537 : TypedTerm cData6894 cData4 :=
  (.fst cData8484)

def cData8538 : TypedFormula cData6894 :=
  (.eq cData8536 cData8537)

def cData8539 : TypedFormula cData6894 :=
  (.conj cData8532 cData8538)

def cData8540 : TypedTerm cData6894 cData7 :=
  (.fst cData8483)

def cData8541 : List Ty :=
  [cData5, cData5, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8542 : TypedTerm cData8541 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8543 : TypedTerm cData8541 cData4 :=
  .one

def cData8544 : TypedTerm cData8541 cData5 :=
  (.bound (.succ .zero))

def cData8545 : TypedTerm cData8541 cData4 :=
  (.fst cData8544)

def cData8546 : TypedTerm cData8541 cData5 :=
  (.bound .zero)

def cData8547 : TypedTerm cData8541 cData4 :=
  (.fst cData8546)

def cData8548 : TypedTerm cData8541 cData4 :=
  (.star cData8547)

def cData8549 : TypedTerm cData8541 cData4 :=
  (.mul cData8545 cData8548)

def cData8550 : TypedTerm cData8541 cData4 :=
  (.snd cData8544)

def cData8551 : TypedTerm cData8541 cData4 :=
  (.snd cData8546)

def cData8552 : TypedTerm cData8541 cData4 :=
  (.star cData8551)

def cData8553 : TypedTerm cData8541 cData4 :=
  (.mul cData8550 cData8552)

def cData8554 : TypedTerm cData8541 cData4 :=
  (.add cData8549 cData8553)

def cData8555 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8554)

def cData8556 : TypedTerm cData8541 cData4 :=
  (.mul cData8555 cData8555)

def cData8557 : TypedTerm cData8541 cData4 :=
  (.mul cData8556 cData8555)

def cData8558 : TypedTerm cData8541 cData4 :=
  (.neg cData8554)

def cData8559 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8558)

def cData8560 : TypedTerm cData8541 cData4 :=
  (.mul cData8559 cData8559)

def cData8561 : TypedTerm cData8541 cData4 :=
  (.mul cData8560 cData8559)

def cData8562 : TypedTerm cData8541 cData4 :=
  (.inv cData8561)

def cData8563 : TypedTerm cData8541 cData4 :=
  (.ite cData8542 cData8557 cData8562)

def cData8564 : TypedTerm cData8489 cData6 :=
  (.lam cData8563)

def cData8565 : TypedTerm cData6894 cData7 :=
  (.lam cData8564)

def cData8566 : TypedFormula cData6894 :=
  (.eq cData8540 cData8565)

def cData8567 : TypedTerm cData6894 cData4 :=
  (.star cData8537)

def cData8568 : TypedTerm cData6894 cData4 :=
  (.mul cData8567 cData8537)

def cData8569 : TypedFormula cData6894 :=
  (.eq cData8568 cData6914)

def cData8570 : TypedTerm cData6894 cData4 :=
  (.mul cData8522 cData8521)

def cData8571 : TypedTerm cData6894 cData4 :=
  (.mul cData8527 cData8526)

def cData8572 : TypedTerm cData6894 cData4 :=
  (.add cData8570 cData8571)

def cData8573 : TypedFormula cData6894 :=
  (.eq cData8572 cData6914)

def cData8574 : TypedFormula cData6894 :=
  (.conj cData8569 cData8573)

def cData8575 : TypedFormula cData6894 :=
  (.conj cData8566 cData8574)

def cData8576 : List Ty :=
  [cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8577 : List Ty :=
  [cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8578 : TypedTerm cData8577 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8579 : TypedTerm cData8577 cData11 :=
  (.snd cData8578)

def cData8580 : TypedTerm cData8577 cData10 :=
  (.snd cData8579)

def cData8581 : TypedTerm cData8577 cData9 :=
  (.snd cData8580)

def cData8582 : TypedTerm cData8577 cData8 :=
  (.bound (.succ .zero))

def cData8583 : TypedTerm cData8577 cData6 :=
  (.app cData8581 cData8582)

def cData8584 : List Ty :=
  [cData5, cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8585 : TypedTerm cData8584 cData16 :=
  (.bound (.succ .zero))

def cData8586 : List Ty :=
  [cData15, cData5, cData16, cData8, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8587 : TypedTerm cData8586 cData15 :=
  (.bound .zero)

def cData8588 : TypedTerm cData8586 cData4 :=
  (.fst cData8587)

def cData8589 : TypedTerm cData8586 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData8590 : TypedTerm cData8586 cData4 :=
  .one

def cData8591 : TypedTerm cData8586 cData5 :=
  (.bound (.succ .zero))

def cData8592 : TypedTerm cData8586 cData4 :=
  (.fst cData8591)

def cData8593 : TypedTerm cData8586 cData5 :=
  (.snd cData8587)

def cData8594 : TypedTerm cData8586 cData4 :=
  (.fst cData8593)

def cData8595 : TypedTerm cData8586 cData4 :=
  (.star cData8594)

def cData8596 : TypedTerm cData8586 cData4 :=
  (.mul cData8592 cData8595)

def cData8597 : TypedTerm cData8586 cData4 :=
  (.snd cData8591)

def cData8598 : TypedTerm cData8586 cData4 :=
  (.snd cData8593)

def cData8599 : TypedTerm cData8586 cData4 :=
  (.star cData8598)

def cData8600 : TypedTerm cData8586 cData4 :=
  (.mul cData8597 cData8599)

def cData8601 : TypedTerm cData8586 cData4 :=
  (.add cData8596 cData8600)

def cData8602 : TypedTerm cData8586 cData4 :=
  (.add cData8590 cData8601)

def cData8603 : TypedTerm cData8586 cData4 :=
  (.mul cData8602 cData8602)

def cData8604 : TypedTerm cData8586 cData4 :=
  (.mul cData8603 cData8602)

def cData8605 : TypedTerm cData8586 cData4 :=
  (.neg cData8601)

def cData8606 : TypedTerm cData8586 cData4 :=
  (.add cData8590 cData8605)

def cData8607 : TypedTerm cData8586 cData4 :=
  (.mul cData8606 cData8606)

def cData8608 : TypedTerm cData8586 cData4 :=
  (.mul cData8607 cData8606)

def cData8609 : TypedTerm cData8586 cData4 :=
  (.inv cData8608)

def cData8610 : TypedTerm cData8586 cData4 :=
  (.ite cData8589 cData8604 cData8609)

def cData8611 : TypedTerm cData8586 cData4 :=
  (.mul cData8588 cData8610)

def cData8612 : TypedTerm cData8584 cData4 :=
  (.sum cData8585 cData8611)

def cData8613 : TypedTerm cData8577 cData6 :=
  (.lam cData8612)

def cData8614 : TypedFormula cData8577 :=
  (.eq cData8583 cData8613)

def cData8615 : TypedFormula cData8576 :=
  (.ex cData16 cData8614)

def cData8616 : TypedFormula cData6894 :=
  (.all cData8 cData8615)

def cData8617 : TypedTerm cData6894 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8618 : TypedTerm cData6894 cData11 :=
  (.snd cData8617)

def cData8619 : TypedTerm cData6894 cData10 :=
  (.snd cData8618)

def cData8620 : TypedTerm cData6894 cData5 :=
  (.fst cData8619)

def cData8621 : TypedTerm cData6894 cData4 :=
  (.fst cData8620)

def cData8622 : TypedTerm cData6894 cData4 :=
  (.star cData8621)

def cData8623 : TypedTerm cData6894 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData8624 : TypedTerm cData6894 cData4 :=
  (.fst cData8623)

def cData8625 : TypedTerm cData6894 cData4 :=
  (.mul cData8622 cData8624)

def cData8626 : TypedTerm cData6894 cData4 :=
  (.snd cData8620)

def cData8627 : TypedTerm cData6894 cData4 :=
  (.star cData8626)

def cData8628 : TypedTerm cData6894 cData4 :=
  (.snd cData8623)

def cData8629 : TypedTerm cData6894 cData4 :=
  (.mul cData8627 cData8628)

def cData8630 : TypedTerm cData6894 cData4 :=
  (.add cData8625 cData8629)

def cData8631 : TypedFormula cData6894 :=
  (.eq cData8630 cData8531)

def cData8632 : TypedTerm cData6894 cData4 :=
  (.mul cData8621 cData8628)

def cData8633 : TypedTerm cData6894 cData4 :=
  (.mul cData8626 cData8624)

def cData8634 : TypedTerm cData6894 cData4 :=
  (.neg cData8633)

def cData8635 : TypedTerm cData6894 cData4 :=
  (.add cData8632 cData8634)

def cData8636 : TypedTerm cData6894 cData4 :=
  (.fst cData8618)

def cData8637 : TypedFormula cData6894 :=
  (.eq cData8635 cData8636)

def cData8638 : TypedFormula cData6894 :=
  (.conj cData8631 cData8637)

def cData8639 : TypedTerm cData8489 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData8640 : TypedTerm cData8489 cData11 :=
  (.snd cData8639)

def cData8641 : TypedTerm cData8489 cData10 :=
  (.snd cData8640)

def cData8642 : TypedTerm cData8489 cData5 :=
  (.fst cData8641)

def cData8643 : TypedTerm cData8489 cData4 :=
  (.fst cData8642)

def cData8644 : TypedTerm cData8489 cData4 :=
  (.star cData8643)

def cData8645 : TypedTerm cData8489 cData5 :=
  (.bound .zero)

def cData8646 : TypedTerm cData8489 cData4 :=
  (.fst cData8645)

def cData8647 : TypedTerm cData8489 cData4 :=
  (.mul cData8644 cData8646)

def cData8648 : TypedTerm cData8489 cData4 :=
  (.snd cData8642)

def cData8649 : TypedTerm cData8489 cData4 :=
  (.star cData8648)

def cData8650 : TypedTerm cData8489 cData4 :=
  (.snd cData8645)

def cData8651 : TypedTerm cData8489 cData4 :=
  (.mul cData8649 cData8650)

def cData8652 : TypedTerm cData8489 cData4 :=
  (.add cData8647 cData8651)

def cData8653 : TypedTerm cData8489 cData4 :=
  .zero

def cData8654 : TypedFormula cData8489 :=
  (.eq cData8652 cData8653)

def cData8655 : TypedTerm cData8489 cData4 :=
  (.mul cData8643 cData8650)

def cData8656 : TypedTerm cData8489 cData4 :=
  (.mul cData8648 cData8646)

def cData8657 : TypedTerm cData8489 cData4 :=
  (.neg cData8656)

def cData8658 : TypedTerm cData8489 cData4 :=
  (.add cData8655 cData8657)

def cData8659 : TypedTerm cData8489 cData4 :=
  (.fst cData8640)

def cData8660 : TypedFormula cData8489 :=
  (.eq cData8658 cData8659)

def cData8661 : TypedFormula cData8489 :=
  (.conj cData8654 cData8660)

def cData8662 : TypedTerm cData8489 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData8663 : TypedFormula cData8489 :=
  (.eq cData8645 cData8662)

def cData8664 : TypedFormula cData8489 :=
  (.imp cData8661 cData8663)

def cData8665 : TypedFormula cData6894 :=
  (.all cData5 cData8664)

def cData8666 : TypedFormula cData6894 :=
  (.conj cData8638 cData8665)

def cData8667 : TypedTerm cData8577 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData8668 : TypedTerm cData8577 cData11 :=
  (.snd cData8667)

def cData8669 : TypedTerm cData8577 cData10 :=
  (.snd cData8668)

def cData8670 : TypedTerm cData8577 cData9 :=
  (.snd cData8669)

def cData8671 : TypedTerm cData8577 cData6 :=
  (.app cData8670 cData8582)

def cData8672 : TypedTerm cData8586 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData8673 : TypedTerm cData8586 cData4 :=
  (.ite cData8672 cData8604 cData8609)

def cData8674 : TypedTerm cData8586 cData4 :=
  (.mul cData8588 cData8673)

def cData8675 : TypedTerm cData8584 cData4 :=
  (.sum cData8585 cData8674)

def cData8676 : TypedTerm cData8577 cData6 :=
  (.lam cData8675)

def cData8677 : TypedFormula cData8577 :=
  (.eq cData8671 cData8676)

def cData8678 : TypedFormula cData8576 :=
  (.ex cData16 cData8677)

def cData8679 : TypedFormula cData6894 :=
  (.all cData8 cData8678)

def cData8680 : TypedTerm cData6894 cData7 :=
  (.fst cData8617)

def cData8681 : TypedTerm cData8541 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData8682 : TypedTerm cData8541 cData4 :=
  (.ite cData8681 cData8557 cData8562)

def cData8683 : TypedTerm cData8489 cData6 :=
  (.lam cData8682)

def cData8684 : TypedTerm cData6894 cData7 :=
  (.lam cData8683)

def cData8685 : TypedFormula cData6894 :=
  (.eq cData8680 cData8684)

def cData8686 : TypedTerm cData6894 cData4 :=
  (.star cData8636)

def cData8687 : TypedTerm cData6894 cData4 :=
  (.mul cData8686 cData8636)

def cData8688 : TypedFormula cData6894 :=
  (.eq cData8687 cData6914)

def cData8689 : TypedTerm cData6894 cData4 :=
  (.mul cData8622 cData8621)

def cData8690 : TypedTerm cData6894 cData4 :=
  (.mul cData8627 cData8626)

def cData8691 : TypedTerm cData6894 cData4 :=
  (.add cData8689 cData8690)

def cData8692 : TypedFormula cData6894 :=
  (.eq cData8691 cData6914)

def cData8693 : TypedFormula cData6894 :=
  (.conj cData8688 cData8692)

def cData8694 : TypedFormula cData6894 :=
  (.conj cData8685 cData8693)

def cData8695 : TypedFormula cData6894 :=
  (.conj cData8679 cData8694)

def cData8696 : List (TypedFormula cData6894) :=
  [cData8519, cData8539, cData8575, cData8616, cData8666, cData8695]

def cData8697 : TypedTerm cData6894 cData4 :=
  (.star cData6904)

def cData8698 : TypedTerm cData6894 cData4 :=
  (.mul cData6916 cData8697)

def cData8699 : TypedTerm cData6894 cData4 :=
  (.star cData6909)

def cData8700 : TypedTerm cData6894 cData4 :=
  (.mul cData6919 cData8699)

def cData8701 : TypedTerm cData6894 cData4 :=
  (.add cData8698 cData8700)

def cData8702 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8701)

def cData8703 : TypedTerm cData6894 cData4 :=
  (.mul cData8702 cData8702)

def cData8704 : TypedTerm cData6894 cData4 :=
  (.mul cData8703 cData8702)

def cData8705 : TypedTerm cData6894 cData4 :=
  (.neg cData8701)

def cData8706 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8705)

def cData8707 : TypedTerm cData6894 cData4 :=
  (.mul cData8706 cData8706)

def cData8708 : TypedTerm cData6894 cData4 :=
  (.mul cData8707 cData8706)

def cData8709 : TypedTerm cData6894 cData4 :=
  (.inv cData8708)

def cData8710 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData8704 cData8709)

def cData8711 : TypedTerm cData6894 cData4 :=
  (.mul cData6896 cData8710)

def cData8712 : TypedTerm cData6894 cData4 :=
  (.mul cData6938 cData6917)

def cData8713 : TypedTerm cData6894 cData4 :=
  (.mul cData6943 cData6920)

def cData8714 : TypedTerm cData6894 cData4 :=
  (.add cData8712 cData8713)

def cData8715 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8714)

def cData8716 : TypedTerm cData6894 cData4 :=
  (.mul cData8715 cData8715)

def cData8717 : TypedTerm cData6894 cData4 :=
  (.mul cData8716 cData8715)

def cData8718 : TypedTerm cData6894 cData4 :=
  (.neg cData8714)

def cData8719 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8718)

def cData8720 : TypedTerm cData6894 cData4 :=
  (.mul cData8719 cData8719)

def cData8721 : TypedTerm cData6894 cData4 :=
  (.mul cData8720 cData8719)

def cData8722 : TypedTerm cData6894 cData4 :=
  (.inv cData8721)

def cData8723 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData8717 cData8722)

def cData8724 : TypedTerm cData6894 cData4 :=
  (.mul cData6896 cData8723)

def cData8725 : TypedFormula cData6894 :=
  (.eq cData8711 cData8724)

def cData8726 : TypedFormula cData6894 :=
  (.imp cData8725 cData8480)

def cProof56 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.mul (.fst (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.snd (.pair (.fst (.bound 0)) (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))))))))))))

theorem cAccepted56 : checkTyped inferRule cData6894 cData8696 cData8726 cProof56 = true :=
  by decide +kernel

def cData8727 : TypedTerm cData6894 cData4 :=
  (.fst cData6910)

def cData8728 : TypedTerm cData6894 cData4 :=
  (.star cData8727)

def cData8729 : TypedTerm cData6894 cData4 :=
  (.mul cData6916 cData8728)

def cData8730 : TypedTerm cData6894 cData4 :=
  (.snd cData6910)

def cData8731 : TypedTerm cData6894 cData4 :=
  (.star cData8730)

def cData8732 : TypedTerm cData6894 cData4 :=
  (.mul cData6919 cData8731)

def cData8733 : TypedTerm cData6894 cData4 :=
  (.add cData8729 cData8732)

def cData8734 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8733)

def cData8735 : TypedTerm cData6894 cData4 :=
  (.mul cData8734 cData8734)

def cData8736 : TypedTerm cData6894 cData4 :=
  (.mul cData8735 cData8734)

def cData8737 : TypedTerm cData6894 cData4 :=
  (.neg cData8733)

def cData8738 : TypedTerm cData6894 cData4 :=
  (.add cData6914 cData8737)

def cData8739 : TypedTerm cData6894 cData4 :=
  (.mul cData8738 cData8738)

def cData8740 : TypedTerm cData6894 cData4 :=
  (.mul cData8739 cData8738)

def cData8741 : TypedTerm cData6894 cData4 :=
  (.inv cData8740)

def cData8742 : TypedTerm cData6894 cData4 :=
  (.ite cData6913 cData8736 cData8741)

def cData8743 : TypedTerm cData6894 cData4 :=
  (.mul cData6896 cData8742)

def cData8744 : TypedFormula cData6894 :=
  (.eq cData8743 cData6959)

def cData8745 : TypedFormula cData6894 :=
  (.imp cData8744 cData8725)

def cProof57 : P :=
  (.rule (.inl (.inr (.inl (.normalizeFormula 2 32 (.eq (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.add .one (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 2)) (.star (.fst (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0))))))))) (.mul (.snd (.bound 2)) (.star (.snd (.pair (.add (.mul (.bound 6) (.fst (.snd (.bound 0)))) (.mul (.bound 5) (.snd (.snd (.bound 0))))) (.add (.mul (.bound 4) (.fst (.snd (.bound 0)))) (.mul (.bound 3) (.snd (.snd (.bound 0)))))))))))))))) (.mul (.fst (.bound 0)) (.ite (.bound 7) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.fst (.snd (.bound 0))))) (.mul (.snd (.pair (.add (.mul (.star (.bound 6)) (.fst (.bound 2))) (.mul (.star (.bound 4)) (.snd (.bound 2)))) (.add (.mul (.star (.bound 5)) (.fst (.bound 2))) (.mul (.star (.bound 3)) (.snd (.bound 2)))))) (.star (.snd (.snd (.bound 0))))))))))))))))))

theorem cAccepted57 : checkTyped inferRule cData6894 cData8696 cData8745 cProof57 = true :=
  by decide +kernel

def cData8746 : TypedFormula cData6894 :=
  (.eq cData8742 cData6958)

def cData8747 : TypedTerm cData8489 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData8748 : TypedTerm cData8489 cData4 :=
  .one

def cData8749 : TypedTerm cData8489 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData8750 : TypedTerm cData8489 cData4 :=
  (.fst cData8749)

def cData8751 : TypedTerm cData8489 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData8752 : TypedTerm cData8489 cData4 :=
  (.mul cData8751 cData8646)

def cData8753 : TypedTerm cData8489 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData8754 : TypedTerm cData8489 cData4 :=
  (.mul cData8753 cData8650)

def cData8755 : TypedTerm cData8489 cData4 :=
  (.add cData8752 cData8754)

def cData8756 : TypedTerm cData8489 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData8757 : TypedTerm cData8489 cData4 :=
  (.mul cData8756 cData8646)

def cData8758 : TypedTerm cData8489 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData8759 : TypedTerm cData8489 cData4 :=
  (.mul cData8758 cData8650)

def cData8760 : TypedTerm cData8489 cData4 :=
  (.add cData8757 cData8759)

def cData8761 : TypedTerm cData8489 cData5 :=
  (.pair cData8755 cData8760)

def cData8762 : TypedTerm cData8489 cData4 :=
  (.fst cData8761)

def cData8763 : TypedTerm cData8489 cData4 :=
  (.star cData8762)

def cData8764 : TypedTerm cData8489 cData4 :=
  (.mul cData8750 cData8763)

def cData8765 : TypedTerm cData8489 cData4 :=
  (.snd cData8749)

def cData8766 : TypedTerm cData8489 cData4 :=
  (.snd cData8761)

def cData8767 : TypedTerm cData8489 cData4 :=
  (.star cData8766)

def cData8768 : TypedTerm cData8489 cData4 :=
  (.mul cData8765 cData8767)

def cData8769 : TypedTerm cData8489 cData4 :=
  (.add cData8764 cData8768)

def cData8770 : TypedTerm cData8489 cData4 :=
  (.add cData8748 cData8769)

def cData8771 : TypedTerm cData8489 cData4 :=
  (.mul cData8770 cData8770)

def cData8772 : TypedTerm cData8489 cData4 :=
  (.mul cData8771 cData8770)

def cData8773 : TypedTerm cData8489 cData4 :=
  (.neg cData8769)

def cData8774 : TypedTerm cData8489 cData4 :=
  (.add cData8748 cData8773)

def cData8775 : TypedTerm cData8489 cData4 :=
  (.mul cData8774 cData8774)

def cData8776 : TypedTerm cData8489 cData4 :=
  (.mul cData8775 cData8774)

def cData8777 : TypedTerm cData8489 cData4 :=
  (.inv cData8776)

def cData8778 : TypedTerm cData8489 cData4 :=
  (.ite cData8747 cData8772 cData8777)

def cData8779 : TypedTerm cData8489 cData4 :=
  (.star cData8751)

def cData8780 : TypedTerm cData8489 cData4 :=
  (.mul cData8779 cData8750)

def cData8781 : TypedTerm cData8489 cData4 :=
  (.star cData8756)

def cData8782 : TypedTerm cData8489 cData4 :=
  (.mul cData8781 cData8765)

def cData8783 : TypedTerm cData8489 cData4 :=
  (.add cData8780 cData8782)

def cData8784 : TypedTerm cData8489 cData4 :=
  (.star cData8753)

def cData8785 : TypedTerm cData8489 cData4 :=
  (.mul cData8784 cData8750)

def cData8786 : TypedTerm cData8489 cData4 :=
  (.star cData8758)

def cData8787 : TypedTerm cData8489 cData4 :=
  (.mul cData8786 cData8765)

def cData8788 : TypedTerm cData8489 cData4 :=
  (.add cData8785 cData8787)

def cData8789 : TypedTerm cData8489 cData5 :=
  (.pair cData8783 cData8788)

def cData8790 : TypedTerm cData8489 cData4 :=
  (.fst cData8789)

def cData8791 : TypedTerm cData8489 cData4 :=
  (.star cData8646)

def cData8792 : TypedTerm cData8489 cData4 :=
  (.mul cData8790 cData8791)

def cData8793 : TypedTerm cData8489 cData4 :=
  (.snd cData8789)

def cData8794 : TypedTerm cData8489 cData4 :=
  (.star cData8650)

def cData8795 : TypedTerm cData8489 cData4 :=
  (.mul cData8793 cData8794)

def cData8796 : TypedTerm cData8489 cData4 :=
  (.add cData8792 cData8795)

def cData8797 : TypedTerm cData8489 cData4 :=
  (.add cData8748 cData8796)

def cData8798 : TypedTerm cData8489 cData4 :=
  (.mul cData8797 cData8797)

def cData8799 : TypedTerm cData8489 cData4 :=
  (.mul cData8798 cData8797)

def cData8800 : TypedTerm cData8489 cData4 :=
  (.neg cData8796)

def cData8801 : TypedTerm cData8489 cData4 :=
  (.add cData8748 cData8800)

def cData8802 : TypedTerm cData8489 cData4 :=
  (.mul cData8801 cData8801)

def cData8803 : TypedTerm cData8489 cData4 :=
  (.mul cData8802 cData8801)

def cData8804 : TypedTerm cData8489 cData4 :=
  (.inv cData8803)

def cData8805 : TypedTerm cData8489 cData4 :=
  (.ite cData8747 cData8799 cData8804)

def cData8806 : TypedFormula cData8489 :=
  (.eq cData8778 cData8805)

def cData8807 : TypedFormula cData6894 :=
  (.all cData5 cData8806)

def cData8808 : TypedTerm cData8541 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8809 : TypedTerm cData8541 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData8810 : TypedTerm cData8541 cData4 :=
  (.mul cData8809 cData8547)

def cData8811 : TypedTerm cData8541 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData8812 : TypedTerm cData8541 cData4 :=
  (.mul cData8811 cData8551)

def cData8813 : TypedTerm cData8541 cData4 :=
  (.add cData8810 cData8812)

def cData8814 : TypedTerm cData8541 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData8815 : TypedTerm cData8541 cData4 :=
  (.mul cData8814 cData8547)

def cData8816 : TypedTerm cData8541 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData8817 : TypedTerm cData8541 cData4 :=
  (.mul cData8816 cData8551)

def cData8818 : TypedTerm cData8541 cData4 :=
  (.add cData8815 cData8817)

def cData8819 : TypedTerm cData8541 cData5 :=
  (.pair cData8813 cData8818)

def cData8820 : TypedTerm cData8541 cData4 :=
  (.fst cData8819)

def cData8821 : TypedTerm cData8541 cData4 :=
  (.star cData8820)

def cData8822 : TypedTerm cData8541 cData4 :=
  (.mul cData8545 cData8821)

def cData8823 : TypedTerm cData8541 cData4 :=
  (.snd cData8819)

def cData8824 : TypedTerm cData8541 cData4 :=
  (.star cData8823)

def cData8825 : TypedTerm cData8541 cData4 :=
  (.mul cData8550 cData8824)

def cData8826 : TypedTerm cData8541 cData4 :=
  (.add cData8822 cData8825)

def cData8827 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8826)

def cData8828 : TypedTerm cData8541 cData4 :=
  (.mul cData8827 cData8827)

def cData8829 : TypedTerm cData8541 cData4 :=
  (.mul cData8828 cData8827)

def cData8830 : TypedTerm cData8541 cData4 :=
  (.neg cData8826)

def cData8831 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8830)

def cData8832 : TypedTerm cData8541 cData4 :=
  (.mul cData8831 cData8831)

def cData8833 : TypedTerm cData8541 cData4 :=
  (.mul cData8832 cData8831)

def cData8834 : TypedTerm cData8541 cData4 :=
  (.inv cData8833)

def cData8835 : TypedTerm cData8541 cData4 :=
  (.ite cData8808 cData8829 cData8834)

def cData8836 : TypedTerm cData8541 cData4 :=
  (.star cData8809)

def cData8837 : TypedTerm cData8541 cData4 :=
  (.mul cData8836 cData8545)

def cData8838 : TypedTerm cData8541 cData4 :=
  (.star cData8814)

def cData8839 : TypedTerm cData8541 cData4 :=
  (.mul cData8838 cData8550)

def cData8840 : TypedTerm cData8541 cData4 :=
  (.add cData8837 cData8839)

def cData8841 : TypedTerm cData8541 cData4 :=
  (.star cData8811)

def cData8842 : TypedTerm cData8541 cData4 :=
  (.mul cData8841 cData8545)

def cData8843 : TypedTerm cData8541 cData4 :=
  (.star cData8816)

def cData8844 : TypedTerm cData8541 cData4 :=
  (.mul cData8843 cData8550)

def cData8845 : TypedTerm cData8541 cData4 :=
  (.add cData8842 cData8844)

def cData8846 : TypedTerm cData8541 cData5 :=
  (.pair cData8840 cData8845)

def cData8847 : TypedTerm cData8541 cData4 :=
  (.fst cData8846)

def cData8848 : TypedTerm cData8541 cData4 :=
  (.mul cData8847 cData8548)

def cData8849 : TypedTerm cData8541 cData4 :=
  (.snd cData8846)

def cData8850 : TypedTerm cData8541 cData4 :=
  (.mul cData8849 cData8552)

def cData8851 : TypedTerm cData8541 cData4 :=
  (.add cData8848 cData8850)

def cData8852 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8851)

def cData8853 : TypedTerm cData8541 cData4 :=
  (.mul cData8852 cData8852)

def cData8854 : TypedTerm cData8541 cData4 :=
  (.mul cData8853 cData8852)

def cData8855 : TypedTerm cData8541 cData4 :=
  (.neg cData8851)

def cData8856 : TypedTerm cData8541 cData4 :=
  (.add cData8543 cData8855)

def cData8857 : TypedTerm cData8541 cData4 :=
  (.mul cData8856 cData8856)

def cData8858 : TypedTerm cData8541 cData4 :=
  (.mul cData8857 cData8856)

def cData8859 : TypedTerm cData8541 cData4 :=
  (.inv cData8858)

def cData8860 : TypedTerm cData8541 cData4 :=
  (.ite cData8808 cData8854 cData8859)

def cData8861 : TypedFormula cData8541 :=
  (.eq cData8835 cData8860)

def cData8862 : TypedFormula cData8489 :=
  (.all cData5 cData8861)

def cData8863 : TypedFormula cData6894 :=
  (.all cData5 cData8862)

def cData8864 : List Ty :=
  [cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8865 : List Ty :=
  [cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8866 : List Ty :=
  [cData5, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8867 : TypedTerm cData8866 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8868 : TypedTerm cData8866 cData4 :=
  .one

def cData8869 : TypedTerm cData8866 cData5 :=
  (.bound (.succ .zero))

def cData8870 : TypedTerm cData8866 cData4 :=
  (.fst cData8869)

def cData8871 : TypedTerm cData8866 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8872 : TypedTerm cData8866 cData5 :=
  (.bound .zero)

def cData8873 : TypedTerm cData8866 cData4 :=
  (.fst cData8872)

def cData8874 : TypedTerm cData8866 cData4 :=
  (.mul cData8871 cData8873)

def cData8875 : TypedTerm cData8866 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData8876 : TypedTerm cData8866 cData4 :=
  (.snd cData8872)

def cData8877 : TypedTerm cData8866 cData4 :=
  (.mul cData8875 cData8876)

def cData8878 : TypedTerm cData8866 cData4 :=
  (.add cData8874 cData8877)

def cData8879 : TypedTerm cData8866 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData8880 : TypedTerm cData8866 cData4 :=
  (.mul cData8879 cData8873)

def cData8881 : TypedTerm cData8866 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData8882 : TypedTerm cData8866 cData4 :=
  (.mul cData8881 cData8876)

def cData8883 : TypedTerm cData8866 cData4 :=
  (.add cData8880 cData8882)

def cData8884 : TypedTerm cData8866 cData5 :=
  (.pair cData8878 cData8883)

def cData8885 : TypedTerm cData8866 cData4 :=
  (.fst cData8884)

def cData8886 : TypedTerm cData8866 cData4 :=
  (.star cData8885)

def cData8887 : TypedTerm cData8866 cData4 :=
  (.mul cData8870 cData8886)

def cData8888 : TypedTerm cData8866 cData4 :=
  (.snd cData8869)

def cData8889 : TypedTerm cData8866 cData4 :=
  (.snd cData8884)

def cData8890 : TypedTerm cData8866 cData4 :=
  (.star cData8889)

def cData8891 : TypedTerm cData8866 cData4 :=
  (.mul cData8888 cData8890)

def cData8892 : TypedTerm cData8866 cData4 :=
  (.add cData8887 cData8891)

def cData8893 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData8892)

def cData8894 : TypedTerm cData8866 cData4 :=
  (.mul cData8893 cData8893)

def cData8895 : TypedTerm cData8866 cData4 :=
  (.mul cData8894 cData8893)

def cData8896 : TypedTerm cData8866 cData4 :=
  (.neg cData8892)

def cData8897 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData8896)

def cData8898 : TypedTerm cData8866 cData4 :=
  (.mul cData8897 cData8897)

def cData8899 : TypedTerm cData8866 cData4 :=
  (.mul cData8898 cData8897)

def cData8900 : TypedTerm cData8866 cData4 :=
  (.inv cData8899)

def cData8901 : TypedTerm cData8866 cData4 :=
  (.ite cData8867 cData8895 cData8900)

def cData8902 : TypedTerm cData8866 cData4 :=
  (.star cData8871)

def cData8903 : TypedTerm cData8866 cData4 :=
  (.mul cData8902 cData8870)

def cData8904 : TypedTerm cData8866 cData4 :=
  (.star cData8879)

def cData8905 : TypedTerm cData8866 cData4 :=
  (.mul cData8904 cData8888)

def cData8906 : TypedTerm cData8866 cData4 :=
  (.add cData8903 cData8905)

def cData8907 : TypedTerm cData8866 cData4 :=
  (.star cData8875)

def cData8908 : TypedTerm cData8866 cData4 :=
  (.mul cData8907 cData8870)

def cData8909 : TypedTerm cData8866 cData4 :=
  (.star cData8881)

def cData8910 : TypedTerm cData8866 cData4 :=
  (.mul cData8909 cData8888)

def cData8911 : TypedTerm cData8866 cData4 :=
  (.add cData8908 cData8910)

def cData8912 : TypedTerm cData8866 cData5 :=
  (.pair cData8906 cData8911)

def cData8913 : TypedTerm cData8866 cData4 :=
  (.fst cData8912)

def cData8914 : TypedTerm cData8866 cData4 :=
  (.star cData8873)

def cData8915 : TypedTerm cData8866 cData4 :=
  (.mul cData8913 cData8914)

def cData8916 : TypedTerm cData8866 cData4 :=
  (.snd cData8912)

def cData8917 : TypedTerm cData8866 cData4 :=
  (.star cData8876)

def cData8918 : TypedTerm cData8866 cData4 :=
  (.mul cData8916 cData8917)

def cData8919 : TypedTerm cData8866 cData4 :=
  (.add cData8915 cData8918)

def cData8920 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData8919)

def cData8921 : TypedTerm cData8866 cData4 :=
  (.mul cData8920 cData8920)

def cData8922 : TypedTerm cData8866 cData4 :=
  (.mul cData8921 cData8920)

def cData8923 : TypedTerm cData8866 cData4 :=
  (.neg cData8919)

def cData8924 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData8923)

def cData8925 : TypedTerm cData8866 cData4 :=
  (.mul cData8924 cData8924)

def cData8926 : TypedTerm cData8866 cData4 :=
  (.mul cData8925 cData8924)

def cData8927 : TypedTerm cData8866 cData4 :=
  (.inv cData8926)

def cData8928 : TypedTerm cData8866 cData4 :=
  (.ite cData8867 cData8922 cData8927)

def cData8929 : TypedFormula cData8866 :=
  (.eq cData8901 cData8928)

def cData8930 : TypedFormula cData8865 :=
  (.all cData5 cData8929)

def cData8931 : TypedFormula cData8864 :=
  (.all cData5 cData8930)

def cData8932 : TypedFormula cData6894 :=
  (.all cData4 cData8931)

def cData8933 : List Ty :=
  [cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8934 : List Ty :=
  [cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8935 : List Ty :=
  [cData5, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData8936 : TypedTerm cData8935 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData8937 : TypedTerm cData8935 cData4 :=
  .one

def cData8938 : TypedTerm cData8935 cData5 :=
  (.bound (.succ .zero))

def cData8939 : TypedTerm cData8935 cData4 :=
  (.fst cData8938)

def cData8940 : TypedTerm cData8935 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

def cData8941 : TypedTerm cData8935 cData5 :=
  (.bound .zero)

def cData8942 : TypedTerm cData8935 cData4 :=
  (.fst cData8941)

def cData8943 : TypedTerm cData8935 cData4 :=
  (.mul cData8940 cData8942)

def cData8944 : TypedTerm cData8935 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

def cData8945 : TypedTerm cData8935 cData4 :=
  (.snd cData8941)

def cData8946 : TypedTerm cData8935 cData4 :=
  (.mul cData8944 cData8945)

def cData8947 : TypedTerm cData8935 cData4 :=
  (.add cData8943 cData8946)

def cData8948 : TypedTerm cData8935 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData8949 : TypedTerm cData8935 cData4 :=
  (.mul cData8948 cData8942)

def cData8950 : TypedTerm cData8935 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData8951 : TypedTerm cData8935 cData4 :=
  (.mul cData8950 cData8945)

def cData8952 : TypedTerm cData8935 cData4 :=
  (.add cData8949 cData8951)

def cData8953 : TypedTerm cData8935 cData5 :=
  (.pair cData8947 cData8952)

def cData8954 : TypedTerm cData8935 cData4 :=
  (.fst cData8953)

def cData8955 : TypedTerm cData8935 cData4 :=
  (.star cData8954)

def cData8956 : TypedTerm cData8935 cData4 :=
  (.mul cData8939 cData8955)

def cData8957 : TypedTerm cData8935 cData4 :=
  (.snd cData8938)

def cData8958 : TypedTerm cData8935 cData4 :=
  (.snd cData8953)

def cData8959 : TypedTerm cData8935 cData4 :=
  (.star cData8958)

def cData8960 : TypedTerm cData8935 cData4 :=
  (.mul cData8957 cData8959)

def cData8961 : TypedTerm cData8935 cData4 :=
  (.add cData8956 cData8960)

def cData8962 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData8961)

def cData8963 : TypedTerm cData8935 cData4 :=
  (.mul cData8962 cData8962)

def cData8964 : TypedTerm cData8935 cData4 :=
  (.mul cData8963 cData8962)

def cData8965 : TypedTerm cData8935 cData4 :=
  (.neg cData8961)

def cData8966 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData8965)

def cData8967 : TypedTerm cData8935 cData4 :=
  (.mul cData8966 cData8966)

def cData8968 : TypedTerm cData8935 cData4 :=
  (.mul cData8967 cData8966)

def cData8969 : TypedTerm cData8935 cData4 :=
  (.inv cData8968)

def cData8970 : TypedTerm cData8935 cData4 :=
  (.ite cData8936 cData8964 cData8969)

def cData8971 : TypedTerm cData8935 cData4 :=
  (.star cData8940)

def cData8972 : TypedTerm cData8935 cData4 :=
  (.mul cData8971 cData8939)

def cData8973 : TypedTerm cData8935 cData4 :=
  (.star cData8948)

def cData8974 : TypedTerm cData8935 cData4 :=
  (.mul cData8973 cData8957)

def cData8975 : TypedTerm cData8935 cData4 :=
  (.add cData8972 cData8974)

def cData8976 : TypedTerm cData8935 cData4 :=
  (.star cData8944)

def cData8977 : TypedTerm cData8935 cData4 :=
  (.mul cData8976 cData8939)

def cData8978 : TypedTerm cData8935 cData4 :=
  (.star cData8950)

def cData8979 : TypedTerm cData8935 cData4 :=
  (.mul cData8978 cData8957)

def cData8980 : TypedTerm cData8935 cData4 :=
  (.add cData8977 cData8979)

def cData8981 : TypedTerm cData8935 cData5 :=
  (.pair cData8975 cData8980)

def cData8982 : TypedTerm cData8935 cData4 :=
  (.fst cData8981)

def cData8983 : TypedTerm cData8935 cData4 :=
  (.star cData8942)

def cData8984 : TypedTerm cData8935 cData4 :=
  (.mul cData8982 cData8983)

def cData8985 : TypedTerm cData8935 cData4 :=
  (.snd cData8981)

def cData8986 : TypedTerm cData8935 cData4 :=
  (.star cData8945)

def cData8987 : TypedTerm cData8935 cData4 :=
  (.mul cData8985 cData8986)

def cData8988 : TypedTerm cData8935 cData4 :=
  (.add cData8984 cData8987)

def cData8989 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData8988)

def cData8990 : TypedTerm cData8935 cData4 :=
  (.mul cData8989 cData8989)

def cData8991 : TypedTerm cData8935 cData4 :=
  (.mul cData8990 cData8989)

def cData8992 : TypedTerm cData8935 cData4 :=
  (.neg cData8988)

def cData8993 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData8992)

def cData8994 : TypedTerm cData8935 cData4 :=
  (.mul cData8993 cData8993)

def cData8995 : TypedTerm cData8935 cData4 :=
  (.mul cData8994 cData8993)

def cData8996 : TypedTerm cData8935 cData4 :=
  (.inv cData8995)

def cData8997 : TypedTerm cData8935 cData4 :=
  (.ite cData8936 cData8991 cData8996)

def cData8998 : TypedFormula cData8935 :=
  (.eq cData8970 cData8997)

def cData8999 : TypedFormula cData8934 :=
  (.all cData5 cData8998)

def cData9000 : TypedFormula cData8933 :=
  (.all cData5 cData8999)

def cData9001 : TypedFormula cData8864 :=
  (.all cData4 cData9000)

def cData9002 : TypedFormula cData6894 :=
  (.all cData4 cData9001)

def cData9003 : List Ty :=
  [cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9004 : List Ty :=
  [cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9005 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9006 : TypedTerm cData9005 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData9007 : TypedTerm cData9005 cData4 :=
  .one

def cData9008 : TypedTerm cData9005 cData5 :=
  (.bound (.succ .zero))

def cData9009 : TypedTerm cData9005 cData4 :=
  (.fst cData9008)

def cData9010 : TypedTerm cData9005 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData9011 : TypedTerm cData9005 cData5 :=
  (.bound .zero)

def cData9012 : TypedTerm cData9005 cData4 :=
  (.fst cData9011)

def cData9013 : TypedTerm cData9005 cData4 :=
  (.mul cData9010 cData9012)

def cData9014 : TypedTerm cData9005 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData9015 : TypedTerm cData9005 cData4 :=
  (.snd cData9011)

def cData9016 : TypedTerm cData9005 cData4 :=
  (.mul cData9014 cData9015)

def cData9017 : TypedTerm cData9005 cData4 :=
  (.add cData9013 cData9016)

def cData9018 : TypedTerm cData9005 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData9019 : TypedTerm cData9005 cData4 :=
  (.mul cData9018 cData9012)

def cData9020 : TypedTerm cData9005 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData9021 : TypedTerm cData9005 cData4 :=
  (.mul cData9020 cData9015)

def cData9022 : TypedTerm cData9005 cData4 :=
  (.add cData9019 cData9021)

def cData9023 : TypedTerm cData9005 cData5 :=
  (.pair cData9017 cData9022)

def cData9024 : TypedTerm cData9005 cData4 :=
  (.fst cData9023)

def cData9025 : TypedTerm cData9005 cData4 :=
  (.star cData9024)

def cData9026 : TypedTerm cData9005 cData4 :=
  (.mul cData9009 cData9025)

def cData9027 : TypedTerm cData9005 cData4 :=
  (.snd cData9008)

def cData9028 : TypedTerm cData9005 cData4 :=
  (.snd cData9023)

def cData9029 : TypedTerm cData9005 cData4 :=
  (.star cData9028)

def cData9030 : TypedTerm cData9005 cData4 :=
  (.mul cData9027 cData9029)

def cData9031 : TypedTerm cData9005 cData4 :=
  (.add cData9026 cData9030)

def cData9032 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9031)

def cData9033 : TypedTerm cData9005 cData4 :=
  (.mul cData9032 cData9032)

def cData9034 : TypedTerm cData9005 cData4 :=
  (.mul cData9033 cData9032)

def cData9035 : TypedTerm cData9005 cData4 :=
  (.neg cData9031)

def cData9036 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9035)

def cData9037 : TypedTerm cData9005 cData4 :=
  (.mul cData9036 cData9036)

def cData9038 : TypedTerm cData9005 cData4 :=
  (.mul cData9037 cData9036)

def cData9039 : TypedTerm cData9005 cData4 :=
  (.inv cData9038)

def cData9040 : TypedTerm cData9005 cData4 :=
  (.ite cData9006 cData9034 cData9039)

def cData9041 : TypedTerm cData9005 cData4 :=
  (.star cData9010)

def cData9042 : TypedTerm cData9005 cData4 :=
  (.mul cData9041 cData9009)

def cData9043 : TypedTerm cData9005 cData4 :=
  (.star cData9018)

def cData9044 : TypedTerm cData9005 cData4 :=
  (.mul cData9043 cData9027)

def cData9045 : TypedTerm cData9005 cData4 :=
  (.add cData9042 cData9044)

def cData9046 : TypedTerm cData9005 cData4 :=
  (.star cData9014)

def cData9047 : TypedTerm cData9005 cData4 :=
  (.mul cData9046 cData9009)

def cData9048 : TypedTerm cData9005 cData4 :=
  (.star cData9020)

def cData9049 : TypedTerm cData9005 cData4 :=
  (.mul cData9048 cData9027)

def cData9050 : TypedTerm cData9005 cData4 :=
  (.add cData9047 cData9049)

def cData9051 : TypedTerm cData9005 cData5 :=
  (.pair cData9045 cData9050)

def cData9052 : TypedTerm cData9005 cData4 :=
  (.fst cData9051)

def cData9053 : TypedTerm cData9005 cData4 :=
  (.star cData9012)

def cData9054 : TypedTerm cData9005 cData4 :=
  (.mul cData9052 cData9053)

def cData9055 : TypedTerm cData9005 cData4 :=
  (.snd cData9051)

def cData9056 : TypedTerm cData9005 cData4 :=
  (.star cData9015)

def cData9057 : TypedTerm cData9005 cData4 :=
  (.mul cData9055 cData9056)

def cData9058 : TypedTerm cData9005 cData4 :=
  (.add cData9054 cData9057)

def cData9059 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9058)

def cData9060 : TypedTerm cData9005 cData4 :=
  (.mul cData9059 cData9059)

def cData9061 : TypedTerm cData9005 cData4 :=
  (.mul cData9060 cData9059)

def cData9062 : TypedTerm cData9005 cData4 :=
  (.neg cData9058)

def cData9063 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9062)

def cData9064 : TypedTerm cData9005 cData4 :=
  (.mul cData9063 cData9063)

def cData9065 : TypedTerm cData9005 cData4 :=
  (.mul cData9064 cData9063)

def cData9066 : TypedTerm cData9005 cData4 :=
  (.inv cData9065)

def cData9067 : TypedTerm cData9005 cData4 :=
  (.ite cData9006 cData9061 cData9066)

def cData9068 : TypedFormula cData9005 :=
  (.eq cData9040 cData9067)

def cData9069 : TypedFormula cData9004 :=
  (.all cData5 cData9068)

def cData9070 : TypedFormula cData9003 :=
  (.all cData5 cData9069)

def cData9071 : TypedFormula cData8933 :=
  (.all cData4 cData9070)

def cData9072 : TypedFormula cData8864 :=
  (.all cData4 cData9071)

def cData9073 : TypedFormula cData6894 :=
  (.all cData4 cData9072)

def cData9074 : List Ty :=
  [cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9075 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9076 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9077 : TypedTerm cData9076 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData9078 : TypedTerm cData9076 cData4 :=
  .one

def cData9079 : TypedTerm cData9076 cData5 :=
  (.bound (.succ .zero))

def cData9080 : TypedTerm cData9076 cData4 :=
  (.fst cData9079)

def cData9081 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData9082 : TypedTerm cData9076 cData5 :=
  (.bound .zero)

def cData9083 : TypedTerm cData9076 cData4 :=
  (.fst cData9082)

def cData9084 : TypedTerm cData9076 cData4 :=
  (.mul cData9081 cData9083)

def cData9085 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData9086 : TypedTerm cData9076 cData4 :=
  (.snd cData9082)

def cData9087 : TypedTerm cData9076 cData4 :=
  (.mul cData9085 cData9086)

def cData9088 : TypedTerm cData9076 cData4 :=
  (.add cData9084 cData9087)

def cData9089 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData9090 : TypedTerm cData9076 cData4 :=
  (.mul cData9089 cData9083)

def cData9091 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData9092 : TypedTerm cData9076 cData4 :=
  (.mul cData9091 cData9086)

def cData9093 : TypedTerm cData9076 cData4 :=
  (.add cData9090 cData9092)

def cData9094 : TypedTerm cData9076 cData5 :=
  (.pair cData9088 cData9093)

def cData9095 : TypedTerm cData9076 cData4 :=
  (.fst cData9094)

def cData9096 : TypedTerm cData9076 cData4 :=
  (.star cData9095)

def cData9097 : TypedTerm cData9076 cData4 :=
  (.mul cData9080 cData9096)

def cData9098 : TypedTerm cData9076 cData4 :=
  (.snd cData9079)

def cData9099 : TypedTerm cData9076 cData4 :=
  (.snd cData9094)

def cData9100 : TypedTerm cData9076 cData4 :=
  (.star cData9099)

def cData9101 : TypedTerm cData9076 cData4 :=
  (.mul cData9098 cData9100)

def cData9102 : TypedTerm cData9076 cData4 :=
  (.add cData9097 cData9101)

def cData9103 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9102)

def cData9104 : TypedTerm cData9076 cData4 :=
  (.mul cData9103 cData9103)

def cData9105 : TypedTerm cData9076 cData4 :=
  (.mul cData9104 cData9103)

def cData9106 : TypedTerm cData9076 cData4 :=
  (.neg cData9102)

def cData9107 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9106)

def cData9108 : TypedTerm cData9076 cData4 :=
  (.mul cData9107 cData9107)

def cData9109 : TypedTerm cData9076 cData4 :=
  (.mul cData9108 cData9107)

def cData9110 : TypedTerm cData9076 cData4 :=
  (.inv cData9109)

def cData9111 : TypedTerm cData9076 cData4 :=
  (.ite cData9077 cData9105 cData9110)

def cData9112 : TypedTerm cData9076 cData4 :=
  (.star cData9081)

def cData9113 : TypedTerm cData9076 cData4 :=
  (.mul cData9112 cData9080)

def cData9114 : TypedTerm cData9076 cData4 :=
  (.star cData9089)

def cData9115 : TypedTerm cData9076 cData4 :=
  (.mul cData9114 cData9098)

def cData9116 : TypedTerm cData9076 cData4 :=
  (.add cData9113 cData9115)

def cData9117 : TypedTerm cData9076 cData4 :=
  (.star cData9085)

def cData9118 : TypedTerm cData9076 cData4 :=
  (.mul cData9117 cData9080)

def cData9119 : TypedTerm cData9076 cData4 :=
  (.star cData9091)

def cData9120 : TypedTerm cData9076 cData4 :=
  (.mul cData9119 cData9098)

def cData9121 : TypedTerm cData9076 cData4 :=
  (.add cData9118 cData9120)

def cData9122 : TypedTerm cData9076 cData5 :=
  (.pair cData9116 cData9121)

def cData9123 : TypedTerm cData9076 cData4 :=
  (.fst cData9122)

def cData9124 : TypedTerm cData9076 cData4 :=
  (.star cData9083)

def cData9125 : TypedTerm cData9076 cData4 :=
  (.mul cData9123 cData9124)

def cData9126 : TypedTerm cData9076 cData4 :=
  (.snd cData9122)

def cData9127 : TypedTerm cData9076 cData4 :=
  (.star cData9086)

def cData9128 : TypedTerm cData9076 cData4 :=
  (.mul cData9126 cData9127)

def cData9129 : TypedTerm cData9076 cData4 :=
  (.add cData9125 cData9128)

def cData9130 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9129)

def cData9131 : TypedTerm cData9076 cData4 :=
  (.mul cData9130 cData9130)

def cData9132 : TypedTerm cData9076 cData4 :=
  (.mul cData9131 cData9130)

def cData9133 : TypedTerm cData9076 cData4 :=
  (.neg cData9129)

def cData9134 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9133)

def cData9135 : TypedTerm cData9076 cData4 :=
  (.mul cData9134 cData9134)

def cData9136 : TypedTerm cData9076 cData4 :=
  (.mul cData9135 cData9134)

def cData9137 : TypedTerm cData9076 cData4 :=
  (.inv cData9136)

def cData9138 : TypedTerm cData9076 cData4 :=
  (.ite cData9077 cData9132 cData9137)

def cData9139 : TypedFormula cData9076 :=
  (.eq cData9111 cData9138)

def cData9140 : TypedFormula cData9075 :=
  (.all cData5 cData9139)

def cData9141 : TypedFormula cData9074 :=
  (.all cData5 cData9140)

def cData9142 : TypedFormula cData9003 :=
  (.all cData4 cData9141)

def cData9143 : TypedFormula cData8933 :=
  (.all cData4 cData9142)

def cData9144 : TypedFormula cData8864 :=
  (.all cData4 cData9143)

def cData9145 : TypedFormula cData6894 :=
  (.all cData4 cData9144)

def cData9146 : List Ty :=
  [cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9147 : List Ty :=
  [cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9148 : List Ty :=
  [cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9149 : List Ty :=
  [cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9150 : List Ty :=
  [cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9151 : List Ty :=
  [cData5, cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9152 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData2, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9153 : TypedTerm cData9152 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData9154 : TypedTerm cData9152 cData4 :=
  .one

def cData9155 : TypedTerm cData9152 cData5 :=
  (.bound (.succ .zero))

def cData9156 : TypedTerm cData9152 cData4 :=
  (.fst cData9155)

def cData9157 : TypedTerm cData9152 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData9158 : TypedTerm cData9152 cData5 :=
  (.bound .zero)

def cData9159 : TypedTerm cData9152 cData4 :=
  (.fst cData9158)

def cData9160 : TypedTerm cData9152 cData4 :=
  (.mul cData9157 cData9159)

def cData9161 : TypedTerm cData9152 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData9162 : TypedTerm cData9152 cData4 :=
  (.snd cData9158)

def cData9163 : TypedTerm cData9152 cData4 :=
  (.mul cData9161 cData9162)

def cData9164 : TypedTerm cData9152 cData4 :=
  (.add cData9160 cData9163)

def cData9165 : TypedTerm cData9152 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData9166 : TypedTerm cData9152 cData4 :=
  (.mul cData9165 cData9159)

def cData9167 : TypedTerm cData9152 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData9168 : TypedTerm cData9152 cData4 :=
  (.mul cData9167 cData9162)

def cData9169 : TypedTerm cData9152 cData4 :=
  (.add cData9166 cData9168)

def cData9170 : TypedTerm cData9152 cData5 :=
  (.pair cData9164 cData9169)

def cData9171 : TypedTerm cData9152 cData4 :=
  (.fst cData9170)

def cData9172 : TypedTerm cData9152 cData4 :=
  (.star cData9171)

def cData9173 : TypedTerm cData9152 cData4 :=
  (.mul cData9156 cData9172)

def cData9174 : TypedTerm cData9152 cData4 :=
  (.snd cData9155)

def cData9175 : TypedTerm cData9152 cData4 :=
  (.snd cData9170)

def cData9176 : TypedTerm cData9152 cData4 :=
  (.star cData9175)

def cData9177 : TypedTerm cData9152 cData4 :=
  (.mul cData9174 cData9176)

def cData9178 : TypedTerm cData9152 cData4 :=
  (.add cData9173 cData9177)

def cData9179 : TypedTerm cData9152 cData4 :=
  (.add cData9154 cData9178)

def cData9180 : TypedTerm cData9152 cData4 :=
  (.mul cData9179 cData9179)

def cData9181 : TypedTerm cData9152 cData4 :=
  (.mul cData9180 cData9179)

def cData9182 : TypedTerm cData9152 cData4 :=
  (.neg cData9178)

def cData9183 : TypedTerm cData9152 cData4 :=
  (.add cData9154 cData9182)

def cData9184 : TypedTerm cData9152 cData4 :=
  (.mul cData9183 cData9183)

def cData9185 : TypedTerm cData9152 cData4 :=
  (.mul cData9184 cData9183)

def cData9186 : TypedTerm cData9152 cData4 :=
  (.inv cData9185)

def cData9187 : TypedTerm cData9152 cData4 :=
  (.ite cData9153 cData9181 cData9186)

def cData9188 : TypedTerm cData9152 cData4 :=
  (.star cData9157)

def cData9189 : TypedTerm cData9152 cData4 :=
  (.mul cData9188 cData9156)

def cData9190 : TypedTerm cData9152 cData4 :=
  (.star cData9165)

def cData9191 : TypedTerm cData9152 cData4 :=
  (.mul cData9190 cData9174)

def cData9192 : TypedTerm cData9152 cData4 :=
  (.add cData9189 cData9191)

def cData9193 : TypedTerm cData9152 cData4 :=
  (.star cData9161)

def cData9194 : TypedTerm cData9152 cData4 :=
  (.mul cData9193 cData9156)

def cData9195 : TypedTerm cData9152 cData4 :=
  (.star cData9167)

def cData9196 : TypedTerm cData9152 cData4 :=
  (.mul cData9195 cData9174)

def cData9197 : TypedTerm cData9152 cData4 :=
  (.add cData9194 cData9196)

def cData9198 : TypedTerm cData9152 cData5 :=
  (.pair cData9192 cData9197)

def cData9199 : TypedTerm cData9152 cData4 :=
  (.fst cData9198)

def cData9200 : TypedTerm cData9152 cData4 :=
  (.star cData9159)

def cData9201 : TypedTerm cData9152 cData4 :=
  (.mul cData9199 cData9200)

def cData9202 : TypedTerm cData9152 cData4 :=
  (.snd cData9198)

def cData9203 : TypedTerm cData9152 cData4 :=
  (.star cData9162)

def cData9204 : TypedTerm cData9152 cData4 :=
  (.mul cData9202 cData9203)

def cData9205 : TypedTerm cData9152 cData4 :=
  (.add cData9201 cData9204)

def cData9206 : TypedTerm cData9152 cData4 :=
  (.add cData9154 cData9205)

def cData9207 : TypedTerm cData9152 cData4 :=
  (.mul cData9206 cData9206)

def cData9208 : TypedTerm cData9152 cData4 :=
  (.mul cData9207 cData9206)

def cData9209 : TypedTerm cData9152 cData4 :=
  (.neg cData9205)

def cData9210 : TypedTerm cData9152 cData4 :=
  (.add cData9154 cData9209)

def cData9211 : TypedTerm cData9152 cData4 :=
  (.mul cData9210 cData9210)

def cData9212 : TypedTerm cData9152 cData4 :=
  (.mul cData9211 cData9210)

def cData9213 : TypedTerm cData9152 cData4 :=
  (.inv cData9212)

def cData9214 : TypedTerm cData9152 cData4 :=
  (.ite cData9153 cData9208 cData9213)

def cData9215 : TypedFormula cData9152 :=
  (.eq cData9187 cData9214)

def cData9216 : TypedFormula cData9151 :=
  (.all cData5 cData9215)

def cData9217 : TypedFormula cData9150 :=
  (.all cData5 cData9216)

def cData9218 : TypedFormula cData9149 :=
  (.all cData4 cData9217)

def cData9219 : TypedFormula cData9148 :=
  (.all cData4 cData9218)

def cData9220 : TypedFormula cData9147 :=
  (.all cData4 cData9219)

def cData9221 : TypedFormula cData9146 :=
  (.all cData4 cData9220)

def cData9222 : TypedFormula cData6894 :=
  (.all cData2 cData9221)

def cData9223 : TypedTerm cData9076 cData2 :=
  (.boolean false)

def cData9224 : TypedTerm cData9076 cData4 :=
  (.ite cData9223 cData9105 cData9110)

def cData9225 : TypedTerm cData9076 cData4 :=
  (.ite cData9223 cData9132 cData9137)

def cData9226 : TypedFormula cData9076 :=
  (.eq cData9224 cData9225)

def cData9227 : TypedFormula cData9075 :=
  (.all cData5 cData9226)

def cData9228 : TypedFormula cData9074 :=
  (.all cData5 cData9227)

def cData9229 : TypedFormula cData9003 :=
  (.all cData4 cData9228)

def cData9230 : TypedFormula cData8933 :=
  (.all cData4 cData9229)

def cData9231 : TypedFormula cData8864 :=
  (.all cData4 cData9230)

def cData9232 : TypedFormula cData6894 :=
  (.all cData4 cData9231)

def cData9233 : TypedFormula cData6894 :=
  (.imp cData9232 cData9222)

def cData9234 : TypedTerm cData9076 cData2 :=
  (.boolean true)

def cData9235 : TypedTerm cData9076 cData4 :=
  (.ite cData9234 cData9105 cData9110)

def cData9236 : TypedTerm cData9076 cData4 :=
  (.ite cData9234 cData9132 cData9137)

def cData9237 : TypedFormula cData9076 :=
  (.eq cData9235 cData9236)

def cData9238 : TypedFormula cData9075 :=
  (.all cData5 cData9237)

def cData9239 : TypedFormula cData9074 :=
  (.all cData5 cData9238)

def cData9240 : TypedFormula cData9003 :=
  (.all cData4 cData9239)

def cData9241 : TypedFormula cData8933 :=
  (.all cData4 cData9240)

def cData9242 : TypedFormula cData8864 :=
  (.all cData4 cData9241)

def cData9243 : TypedFormula cData6894 :=
  (.all cData4 cData9242)

def cData9244 : TypedFormula cData6894 :=
  (.imp cData9243 cData9233)

def cProof58 : P :=
  (.rule (.inl (.inr (.inr (.booleanCases (.all .scalar (.all .scalar (.all .scalar (.all .scalar (.all (.prod .scalar .scalar) (.all (.prod .scalar .scalar) (.eq (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.bound 6) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))))))))

theorem cAccepted58 : checkTyped inferRule cData6894 cData8696 cData9244 cProof58 = true :=
  by decide +kernel

def cData9245 : TypedTerm cData8864 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData9246 : TypedTerm cData8864 cData11 :=
  (.snd cData9245)

def cData9247 : TypedTerm cData8864 cData10 :=
  (.snd cData9246)

def cData9248 : TypedTerm cData8864 cData9 :=
  (.snd cData9247)

def cData9249 : TypedTerm cData8864 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData9250 : TypedTerm cData8864 cData6 :=
  (.app cData9248 cData9249)

def cData9251 : TypedTerm cData8865 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def cData9252 : List Ty :=
  [cData15, cData5, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9253 : TypedTerm cData9252 cData15 :=
  (.bound .zero)

def cData9254 : TypedTerm cData9252 cData4 :=
  (.fst cData9253)

def cData9255 : TypedTerm cData9252 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9256 : TypedTerm cData9252 cData4 :=
  .one

def cData9257 : TypedTerm cData9252 cData5 :=
  (.bound (.succ .zero))

def cData9258 : TypedTerm cData9252 cData4 :=
  (.fst cData9257)

def cData9259 : TypedTerm cData9252 cData5 :=
  (.snd cData9253)

def cData9260 : TypedTerm cData9252 cData4 :=
  (.fst cData9259)

def cData9261 : TypedTerm cData9252 cData4 :=
  (.star cData9260)

def cData9262 : TypedTerm cData9252 cData4 :=
  (.mul cData9258 cData9261)

def cData9263 : TypedTerm cData9252 cData4 :=
  (.snd cData9257)

def cData9264 : TypedTerm cData9252 cData4 :=
  (.snd cData9259)

def cData9265 : TypedTerm cData9252 cData4 :=
  (.star cData9264)

def cData9266 : TypedTerm cData9252 cData4 :=
  (.mul cData9263 cData9265)

def cData9267 : TypedTerm cData9252 cData4 :=
  (.add cData9262 cData9266)

def cData9268 : TypedTerm cData9252 cData4 :=
  (.add cData9256 cData9267)

def cData9269 : TypedTerm cData9252 cData4 :=
  (.mul cData9268 cData9268)

def cData9270 : TypedTerm cData9252 cData4 :=
  (.mul cData9269 cData9268)

def cData9271 : TypedTerm cData9252 cData4 :=
  (.neg cData9267)

def cData9272 : TypedTerm cData9252 cData4 :=
  (.add cData9256 cData9271)

def cData9273 : TypedTerm cData9252 cData4 :=
  (.mul cData9272 cData9272)

def cData9274 : TypedTerm cData9252 cData4 :=
  (.mul cData9273 cData9272)

def cData9275 : TypedTerm cData9252 cData4 :=
  (.inv cData9274)

def cData9276 : TypedTerm cData9252 cData4 :=
  (.ite cData9255 cData9270 cData9275)

def cData9277 : TypedTerm cData9252 cData4 :=
  (.mul cData9254 cData9276)

def cData9278 : TypedTerm cData8865 cData4 :=
  (.sum cData9251 cData9277)

def cData9279 : TypedTerm cData8864 cData6 :=
  (.lam cData9278)

def cData9280 : TypedFormula cData8864 :=
  (.eq cData9250 cData9279)

def cData9281 : TypedTerm cData8864 cData5 :=
  (.fst cData9247)

def cData9282 : TypedTerm cData8864 cData4 :=
  (.fst cData9281)

def cData9283 : TypedTerm cData8864 cData4 :=
  (.star cData9282)

def cData9284 : TypedTerm cData8864 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData9285 : TypedTerm cData8864 cData4 :=
  (.fst cData9284)

def cData9286 : TypedTerm cData8864 cData4 :=
  (.mul cData9283 cData9285)

def cData9287 : TypedTerm cData8864 cData4 :=
  (.snd cData9281)

def cData9288 : TypedTerm cData8864 cData4 :=
  (.star cData9287)

def cData9289 : TypedTerm cData8864 cData4 :=
  (.snd cData9284)

def cData9290 : TypedTerm cData8864 cData4 :=
  (.mul cData9288 cData9289)

def cData9291 : TypedTerm cData8864 cData4 :=
  (.add cData9286 cData9290)

def cData9292 : TypedTerm cData8864 cData4 :=
  .zero

def cData9293 : TypedFormula cData8864 :=
  (.eq cData9291 cData9292)

def cData9294 : TypedTerm cData8864 cData4 :=
  (.mul cData9282 cData9289)

def cData9295 : TypedTerm cData8864 cData4 :=
  (.mul cData9287 cData9285)

def cData9296 : TypedTerm cData8864 cData4 :=
  (.neg cData9295)

def cData9297 : TypedTerm cData8864 cData4 :=
  (.add cData9294 cData9296)

def cData9298 : TypedTerm cData8864 cData4 :=
  (.fst cData9246)

def cData9299 : TypedFormula cData8864 :=
  (.eq cData9297 cData9298)

def cData9300 : TypedFormula cData8864 :=
  (.conj cData9293 cData9299)

def cData9301 : TypedTerm cData8864 cData7 :=
  (.fst cData9245)

def cData9302 : TypedTerm cData8866 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9303 : TypedTerm cData8866 cData4 :=
  (.mul cData8870 cData8914)

def cData9304 : TypedTerm cData8866 cData4 :=
  (.mul cData8888 cData8917)

def cData9305 : TypedTerm cData8866 cData4 :=
  (.add cData9303 cData9304)

def cData9306 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData9305)

def cData9307 : TypedTerm cData8866 cData4 :=
  (.mul cData9306 cData9306)

def cData9308 : TypedTerm cData8866 cData4 :=
  (.mul cData9307 cData9306)

def cData9309 : TypedTerm cData8866 cData4 :=
  (.neg cData9305)

def cData9310 : TypedTerm cData8866 cData4 :=
  (.add cData8868 cData9309)

def cData9311 : TypedTerm cData8866 cData4 :=
  (.mul cData9310 cData9310)

def cData9312 : TypedTerm cData8866 cData4 :=
  (.mul cData9311 cData9310)

def cData9313 : TypedTerm cData8866 cData4 :=
  (.inv cData9312)

def cData9314 : TypedTerm cData8866 cData4 :=
  (.ite cData9302 cData9308 cData9313)

def cData9315 : TypedTerm cData8865 cData6 :=
  (.lam cData9314)

def cData9316 : TypedTerm cData8864 cData7 :=
  (.lam cData9315)

def cData9317 : TypedFormula cData8864 :=
  (.eq cData9301 cData9316)

def cData9318 : TypedTerm cData8864 cData4 :=
  (.star cData9298)

def cData9319 : TypedTerm cData8864 cData4 :=
  (.mul cData9318 cData9298)

def cData9320 : TypedTerm cData8864 cData4 :=
  .one

def cData9321 : TypedFormula cData8864 :=
  (.eq cData9319 cData9320)

def cData9322 : TypedTerm cData8864 cData4 :=
  (.mul cData9283 cData9282)

def cData9323 : TypedTerm cData8864 cData4 :=
  (.mul cData9288 cData9287)

def cData9324 : TypedTerm cData8864 cData4 :=
  (.add cData9322 cData9323)

def cData9325 : TypedFormula cData8864 :=
  (.eq cData9324 cData9320)

def cData9326 : TypedFormula cData8864 :=
  (.conj cData9321 cData9325)

def cData9327 : TypedFormula cData8864 :=
  (.conj cData9317 cData9326)

def cData9328 : List Ty :=
  [cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9329 : List Ty :=
  [cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9330 : TypedTerm cData9329 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData9331 : TypedTerm cData9329 cData11 :=
  (.snd cData9330)

def cData9332 : TypedTerm cData9329 cData10 :=
  (.snd cData9331)

def cData9333 : TypedTerm cData9329 cData9 :=
  (.snd cData9332)

def cData9334 : TypedTerm cData9329 cData8 :=
  (.bound (.succ .zero))

def cData9335 : TypedTerm cData9329 cData6 :=
  (.app cData9333 cData9334)

def cData9336 : List Ty :=
  [cData5, cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9337 : TypedTerm cData9336 cData16 :=
  (.bound (.succ .zero))

def cData9338 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9339 : TypedTerm cData9338 cData15 :=
  (.bound .zero)

def cData9340 : TypedTerm cData9338 cData4 :=
  (.fst cData9339)

def cData9341 : TypedTerm cData9338 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9342 : TypedTerm cData9338 cData4 :=
  .one

def cData9343 : TypedTerm cData9338 cData5 :=
  (.bound (.succ .zero))

def cData9344 : TypedTerm cData9338 cData4 :=
  (.fst cData9343)

def cData9345 : TypedTerm cData9338 cData5 :=
  (.snd cData9339)

def cData9346 : TypedTerm cData9338 cData4 :=
  (.fst cData9345)

def cData9347 : TypedTerm cData9338 cData4 :=
  (.star cData9346)

def cData9348 : TypedTerm cData9338 cData4 :=
  (.mul cData9344 cData9347)

def cData9349 : TypedTerm cData9338 cData4 :=
  (.snd cData9343)

def cData9350 : TypedTerm cData9338 cData4 :=
  (.snd cData9345)

def cData9351 : TypedTerm cData9338 cData4 :=
  (.star cData9350)

def cData9352 : TypedTerm cData9338 cData4 :=
  (.mul cData9349 cData9351)

def cData9353 : TypedTerm cData9338 cData4 :=
  (.add cData9348 cData9352)

def cData9354 : TypedTerm cData9338 cData4 :=
  (.add cData9342 cData9353)

def cData9355 : TypedTerm cData9338 cData4 :=
  (.mul cData9354 cData9354)

def cData9356 : TypedTerm cData9338 cData4 :=
  (.mul cData9355 cData9354)

def cData9357 : TypedTerm cData9338 cData4 :=
  (.neg cData9353)

def cData9358 : TypedTerm cData9338 cData4 :=
  (.add cData9342 cData9357)

def cData9359 : TypedTerm cData9338 cData4 :=
  (.mul cData9358 cData9358)

def cData9360 : TypedTerm cData9338 cData4 :=
  (.mul cData9359 cData9358)

def cData9361 : TypedTerm cData9338 cData4 :=
  (.inv cData9360)

def cData9362 : TypedTerm cData9338 cData4 :=
  (.ite cData9341 cData9356 cData9361)

def cData9363 : TypedTerm cData9338 cData4 :=
  (.mul cData9340 cData9362)

def cData9364 : TypedTerm cData9336 cData4 :=
  (.sum cData9337 cData9363)

def cData9365 : TypedTerm cData9329 cData6 :=
  (.lam cData9364)

def cData9366 : TypedFormula cData9329 :=
  (.eq cData9335 cData9365)

def cData9367 : TypedFormula cData9328 :=
  (.ex cData16 cData9366)

def cData9368 : TypedFormula cData8864 :=
  (.all cData8 cData9367)

def cData9369 : TypedTerm cData8864 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9370 : TypedTerm cData8864 cData11 :=
  (.snd cData9369)

def cData9371 : TypedTerm cData8864 cData10 :=
  (.snd cData9370)

def cData9372 : TypedTerm cData8864 cData5 :=
  (.fst cData9371)

def cData9373 : TypedTerm cData8864 cData4 :=
  (.fst cData9372)

def cData9374 : TypedTerm cData8864 cData4 :=
  (.star cData9373)

def cData9375 : TypedTerm cData8864 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData9376 : TypedTerm cData8864 cData4 :=
  (.fst cData9375)

def cData9377 : TypedTerm cData8864 cData4 :=
  (.mul cData9374 cData9376)

def cData9378 : TypedTerm cData8864 cData4 :=
  (.snd cData9372)

def cData9379 : TypedTerm cData8864 cData4 :=
  (.star cData9378)

def cData9380 : TypedTerm cData8864 cData4 :=
  (.snd cData9375)

def cData9381 : TypedTerm cData8864 cData4 :=
  (.mul cData9379 cData9380)

def cData9382 : TypedTerm cData8864 cData4 :=
  (.add cData9377 cData9381)

def cData9383 : TypedFormula cData8864 :=
  (.eq cData9382 cData9292)

def cData9384 : TypedTerm cData8864 cData4 :=
  (.mul cData9373 cData9380)

def cData9385 : TypedTerm cData8864 cData4 :=
  (.mul cData9378 cData9376)

def cData9386 : TypedTerm cData8864 cData4 :=
  (.neg cData9385)

def cData9387 : TypedTerm cData8864 cData4 :=
  (.add cData9384 cData9386)

def cData9388 : TypedTerm cData8864 cData4 :=
  (.fst cData9370)

def cData9389 : TypedFormula cData8864 :=
  (.eq cData9387 cData9388)

def cData9390 : TypedFormula cData8864 :=
  (.conj cData9383 cData9389)

def cData9391 : TypedTerm cData8865 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9392 : TypedTerm cData8865 cData11 :=
  (.snd cData9391)

def cData9393 : TypedTerm cData8865 cData10 :=
  (.snd cData9392)

def cData9394 : TypedTerm cData8865 cData5 :=
  (.fst cData9393)

def cData9395 : TypedTerm cData8865 cData4 :=
  (.fst cData9394)

def cData9396 : TypedTerm cData8865 cData4 :=
  (.star cData9395)

def cData9397 : TypedTerm cData8865 cData5 :=
  (.bound .zero)

def cData9398 : TypedTerm cData8865 cData4 :=
  (.fst cData9397)

def cData9399 : TypedTerm cData8865 cData4 :=
  (.mul cData9396 cData9398)

def cData9400 : TypedTerm cData8865 cData4 :=
  (.snd cData9394)

def cData9401 : TypedTerm cData8865 cData4 :=
  (.star cData9400)

def cData9402 : TypedTerm cData8865 cData4 :=
  (.snd cData9397)

def cData9403 : TypedTerm cData8865 cData4 :=
  (.mul cData9401 cData9402)

def cData9404 : TypedTerm cData8865 cData4 :=
  (.add cData9399 cData9403)

def cData9405 : TypedTerm cData8865 cData4 :=
  .zero

def cData9406 : TypedFormula cData8865 :=
  (.eq cData9404 cData9405)

def cData9407 : TypedTerm cData8865 cData4 :=
  (.mul cData9395 cData9402)

def cData9408 : TypedTerm cData8865 cData4 :=
  (.mul cData9400 cData9398)

def cData9409 : TypedTerm cData8865 cData4 :=
  (.neg cData9408)

def cData9410 : TypedTerm cData8865 cData4 :=
  (.add cData9407 cData9409)

def cData9411 : TypedTerm cData8865 cData4 :=
  (.fst cData9392)

def cData9412 : TypedFormula cData8865 :=
  (.eq cData9410 cData9411)

def cData9413 : TypedFormula cData8865 :=
  (.conj cData9406 cData9412)

def cData9414 : TypedTerm cData8865 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9415 : TypedFormula cData8865 :=
  (.eq cData9397 cData9414)

def cData9416 : TypedFormula cData8865 :=
  (.imp cData9413 cData9415)

def cData9417 : TypedFormula cData8864 :=
  (.all cData5 cData9416)

def cData9418 : TypedFormula cData8864 :=
  (.conj cData9390 cData9417)

def cData9419 : TypedTerm cData9329 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9420 : TypedTerm cData9329 cData11 :=
  (.snd cData9419)

def cData9421 : TypedTerm cData9329 cData10 :=
  (.snd cData9420)

def cData9422 : TypedTerm cData9329 cData9 :=
  (.snd cData9421)

def cData9423 : TypedTerm cData9329 cData6 :=
  (.app cData9422 cData9334)

def cData9424 : TypedTerm cData9338 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData9425 : TypedTerm cData9338 cData4 :=
  (.ite cData9424 cData9356 cData9361)

def cData9426 : TypedTerm cData9338 cData4 :=
  (.mul cData9340 cData9425)

def cData9427 : TypedTerm cData9336 cData4 :=
  (.sum cData9337 cData9426)

def cData9428 : TypedTerm cData9329 cData6 :=
  (.lam cData9427)

def cData9429 : TypedFormula cData9329 :=
  (.eq cData9423 cData9428)

def cData9430 : TypedFormula cData9328 :=
  (.ex cData16 cData9429)

def cData9431 : TypedFormula cData8864 :=
  (.all cData8 cData9430)

def cData9432 : TypedTerm cData8864 cData7 :=
  (.fst cData9369)

def cData9433 : TypedTerm cData8866 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9434 : TypedTerm cData8866 cData4 :=
  (.ite cData9433 cData9308 cData9313)

def cData9435 : TypedTerm cData8865 cData6 :=
  (.lam cData9434)

def cData9436 : TypedTerm cData8864 cData7 :=
  (.lam cData9435)

def cData9437 : TypedFormula cData8864 :=
  (.eq cData9432 cData9436)

def cData9438 : TypedTerm cData8864 cData4 :=
  (.star cData9388)

def cData9439 : TypedTerm cData8864 cData4 :=
  (.mul cData9438 cData9388)

def cData9440 : TypedFormula cData8864 :=
  (.eq cData9439 cData9320)

def cData9441 : TypedTerm cData8864 cData4 :=
  (.mul cData9374 cData9373)

def cData9442 : TypedTerm cData8864 cData4 :=
  (.mul cData9379 cData9378)

def cData9443 : TypedTerm cData8864 cData4 :=
  (.add cData9441 cData9442)

def cData9444 : TypedFormula cData8864 :=
  (.eq cData9443 cData9320)

def cData9445 : TypedFormula cData8864 :=
  (.conj cData9440 cData9444)

def cData9446 : TypedFormula cData8864 :=
  (.conj cData9437 cData9445)

def cData9447 : TypedFormula cData8864 :=
  (.conj cData9431 cData9446)

def cData9448 : List (TypedFormula cData8864) :=
  [cData9280, cData9300, cData9327, cData9368, cData9418, cData9447]

def cData9449 : TypedTerm cData8933 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData9450 : TypedTerm cData8933 cData11 :=
  (.snd cData9449)

def cData9451 : TypedTerm cData8933 cData10 :=
  (.snd cData9450)

def cData9452 : TypedTerm cData8933 cData9 :=
  (.snd cData9451)

def cData9453 : TypedTerm cData8933 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData9454 : TypedTerm cData8933 cData6 :=
  (.app cData9452 cData9453)

def cData9455 : TypedTerm cData8934 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

def cData9456 : List Ty :=
  [cData15, cData5, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9457 : TypedTerm cData9456 cData15 :=
  (.bound .zero)

def cData9458 : TypedTerm cData9456 cData4 :=
  (.fst cData9457)

def cData9459 : TypedTerm cData9456 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9460 : TypedTerm cData9456 cData4 :=
  .one

def cData9461 : TypedTerm cData9456 cData5 :=
  (.bound (.succ .zero))

def cData9462 : TypedTerm cData9456 cData4 :=
  (.fst cData9461)

def cData9463 : TypedTerm cData9456 cData5 :=
  (.snd cData9457)

def cData9464 : TypedTerm cData9456 cData4 :=
  (.fst cData9463)

def cData9465 : TypedTerm cData9456 cData4 :=
  (.star cData9464)

def cData9466 : TypedTerm cData9456 cData4 :=
  (.mul cData9462 cData9465)

def cData9467 : TypedTerm cData9456 cData4 :=
  (.snd cData9461)

def cData9468 : TypedTerm cData9456 cData4 :=
  (.snd cData9463)

def cData9469 : TypedTerm cData9456 cData4 :=
  (.star cData9468)

def cData9470 : TypedTerm cData9456 cData4 :=
  (.mul cData9467 cData9469)

def cData9471 : TypedTerm cData9456 cData4 :=
  (.add cData9466 cData9470)

def cData9472 : TypedTerm cData9456 cData4 :=
  (.add cData9460 cData9471)

def cData9473 : TypedTerm cData9456 cData4 :=
  (.mul cData9472 cData9472)

def cData9474 : TypedTerm cData9456 cData4 :=
  (.mul cData9473 cData9472)

def cData9475 : TypedTerm cData9456 cData4 :=
  (.neg cData9471)

def cData9476 : TypedTerm cData9456 cData4 :=
  (.add cData9460 cData9475)

def cData9477 : TypedTerm cData9456 cData4 :=
  (.mul cData9476 cData9476)

def cData9478 : TypedTerm cData9456 cData4 :=
  (.mul cData9477 cData9476)

def cData9479 : TypedTerm cData9456 cData4 :=
  (.inv cData9478)

def cData9480 : TypedTerm cData9456 cData4 :=
  (.ite cData9459 cData9474 cData9479)

def cData9481 : TypedTerm cData9456 cData4 :=
  (.mul cData9458 cData9480)

def cData9482 : TypedTerm cData8934 cData4 :=
  (.sum cData9455 cData9481)

def cData9483 : TypedTerm cData8933 cData6 :=
  (.lam cData9482)

def cData9484 : TypedFormula cData8933 :=
  (.eq cData9454 cData9483)

def cData9485 : TypedTerm cData8933 cData5 :=
  (.fst cData9451)

def cData9486 : TypedTerm cData8933 cData4 :=
  (.fst cData9485)

def cData9487 : TypedTerm cData8933 cData4 :=
  (.star cData9486)

def cData9488 : TypedTerm cData8933 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData9489 : TypedTerm cData8933 cData4 :=
  (.fst cData9488)

def cData9490 : TypedTerm cData8933 cData4 :=
  (.mul cData9487 cData9489)

def cData9491 : TypedTerm cData8933 cData4 :=
  (.snd cData9485)

def cData9492 : TypedTerm cData8933 cData4 :=
  (.star cData9491)

def cData9493 : TypedTerm cData8933 cData4 :=
  (.snd cData9488)

def cData9494 : TypedTerm cData8933 cData4 :=
  (.mul cData9492 cData9493)

def cData9495 : TypedTerm cData8933 cData4 :=
  (.add cData9490 cData9494)

def cData9496 : TypedTerm cData8933 cData4 :=
  .zero

def cData9497 : TypedFormula cData8933 :=
  (.eq cData9495 cData9496)

def cData9498 : TypedTerm cData8933 cData4 :=
  (.mul cData9486 cData9493)

def cData9499 : TypedTerm cData8933 cData4 :=
  (.mul cData9491 cData9489)

def cData9500 : TypedTerm cData8933 cData4 :=
  (.neg cData9499)

def cData9501 : TypedTerm cData8933 cData4 :=
  (.add cData9498 cData9500)

def cData9502 : TypedTerm cData8933 cData4 :=
  (.fst cData9450)

def cData9503 : TypedFormula cData8933 :=
  (.eq cData9501 cData9502)

def cData9504 : TypedFormula cData8933 :=
  (.conj cData9497 cData9503)

def cData9505 : TypedTerm cData8933 cData7 :=
  (.fst cData9449)

def cData9506 : TypedTerm cData8935 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9507 : TypedTerm cData8935 cData4 :=
  (.mul cData8939 cData8983)

def cData9508 : TypedTerm cData8935 cData4 :=
  (.mul cData8957 cData8986)

def cData9509 : TypedTerm cData8935 cData4 :=
  (.add cData9507 cData9508)

def cData9510 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData9509)

def cData9511 : TypedTerm cData8935 cData4 :=
  (.mul cData9510 cData9510)

def cData9512 : TypedTerm cData8935 cData4 :=
  (.mul cData9511 cData9510)

def cData9513 : TypedTerm cData8935 cData4 :=
  (.neg cData9509)

def cData9514 : TypedTerm cData8935 cData4 :=
  (.add cData8937 cData9513)

def cData9515 : TypedTerm cData8935 cData4 :=
  (.mul cData9514 cData9514)

def cData9516 : TypedTerm cData8935 cData4 :=
  (.mul cData9515 cData9514)

def cData9517 : TypedTerm cData8935 cData4 :=
  (.inv cData9516)

def cData9518 : TypedTerm cData8935 cData4 :=
  (.ite cData9506 cData9512 cData9517)

def cData9519 : TypedTerm cData8934 cData6 :=
  (.lam cData9518)

def cData9520 : TypedTerm cData8933 cData7 :=
  (.lam cData9519)

def cData9521 : TypedFormula cData8933 :=
  (.eq cData9505 cData9520)

def cData9522 : TypedTerm cData8933 cData4 :=
  (.star cData9502)

def cData9523 : TypedTerm cData8933 cData4 :=
  (.mul cData9522 cData9502)

def cData9524 : TypedTerm cData8933 cData4 :=
  .one

def cData9525 : TypedFormula cData8933 :=
  (.eq cData9523 cData9524)

def cData9526 : TypedTerm cData8933 cData4 :=
  (.mul cData9487 cData9486)

def cData9527 : TypedTerm cData8933 cData4 :=
  (.mul cData9492 cData9491)

def cData9528 : TypedTerm cData8933 cData4 :=
  (.add cData9526 cData9527)

def cData9529 : TypedFormula cData8933 :=
  (.eq cData9528 cData9524)

def cData9530 : TypedFormula cData8933 :=
  (.conj cData9525 cData9529)

def cData9531 : TypedFormula cData8933 :=
  (.conj cData9521 cData9530)

def cData9532 : List Ty :=
  [cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9533 : List Ty :=
  [cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9534 : TypedTerm cData9533 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9535 : TypedTerm cData9533 cData11 :=
  (.snd cData9534)

def cData9536 : TypedTerm cData9533 cData10 :=
  (.snd cData9535)

def cData9537 : TypedTerm cData9533 cData9 :=
  (.snd cData9536)

def cData9538 : TypedTerm cData9533 cData8 :=
  (.bound (.succ .zero))

def cData9539 : TypedTerm cData9533 cData6 :=
  (.app cData9537 cData9538)

def cData9540 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9541 : TypedTerm cData9540 cData16 :=
  (.bound (.succ .zero))

def cData9542 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9543 : TypedTerm cData9542 cData15 :=
  (.bound .zero)

def cData9544 : TypedTerm cData9542 cData4 :=
  (.fst cData9543)

def cData9545 : TypedTerm cData9542 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9546 : TypedTerm cData9542 cData4 :=
  .one

def cData9547 : TypedTerm cData9542 cData5 :=
  (.bound (.succ .zero))

def cData9548 : TypedTerm cData9542 cData4 :=
  (.fst cData9547)

def cData9549 : TypedTerm cData9542 cData5 :=
  (.snd cData9543)

def cData9550 : TypedTerm cData9542 cData4 :=
  (.fst cData9549)

def cData9551 : TypedTerm cData9542 cData4 :=
  (.star cData9550)

def cData9552 : TypedTerm cData9542 cData4 :=
  (.mul cData9548 cData9551)

def cData9553 : TypedTerm cData9542 cData4 :=
  (.snd cData9547)

def cData9554 : TypedTerm cData9542 cData4 :=
  (.snd cData9549)

def cData9555 : TypedTerm cData9542 cData4 :=
  (.star cData9554)

def cData9556 : TypedTerm cData9542 cData4 :=
  (.mul cData9553 cData9555)

def cData9557 : TypedTerm cData9542 cData4 :=
  (.add cData9552 cData9556)

def cData9558 : TypedTerm cData9542 cData4 :=
  (.add cData9546 cData9557)

def cData9559 : TypedTerm cData9542 cData4 :=
  (.mul cData9558 cData9558)

def cData9560 : TypedTerm cData9542 cData4 :=
  (.mul cData9559 cData9558)

def cData9561 : TypedTerm cData9542 cData4 :=
  (.neg cData9557)

def cData9562 : TypedTerm cData9542 cData4 :=
  (.add cData9546 cData9561)

def cData9563 : TypedTerm cData9542 cData4 :=
  (.mul cData9562 cData9562)

def cData9564 : TypedTerm cData9542 cData4 :=
  (.mul cData9563 cData9562)

def cData9565 : TypedTerm cData9542 cData4 :=
  (.inv cData9564)

def cData9566 : TypedTerm cData9542 cData4 :=
  (.ite cData9545 cData9560 cData9565)

def cData9567 : TypedTerm cData9542 cData4 :=
  (.mul cData9544 cData9566)

def cData9568 : TypedTerm cData9540 cData4 :=
  (.sum cData9541 cData9567)

def cData9569 : TypedTerm cData9533 cData6 :=
  (.lam cData9568)

def cData9570 : TypedFormula cData9533 :=
  (.eq cData9539 cData9569)

def cData9571 : TypedFormula cData9532 :=
  (.ex cData16 cData9570)

def cData9572 : TypedFormula cData8933 :=
  (.all cData8 cData9571)

def cData9573 : TypedTerm cData8933 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9574 : TypedTerm cData8933 cData11 :=
  (.snd cData9573)

def cData9575 : TypedTerm cData8933 cData10 :=
  (.snd cData9574)

def cData9576 : TypedTerm cData8933 cData5 :=
  (.fst cData9575)

def cData9577 : TypedTerm cData8933 cData4 :=
  (.fst cData9576)

def cData9578 : TypedTerm cData8933 cData4 :=
  (.star cData9577)

def cData9579 : TypedTerm cData8933 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9580 : TypedTerm cData8933 cData4 :=
  (.fst cData9579)

def cData9581 : TypedTerm cData8933 cData4 :=
  (.mul cData9578 cData9580)

def cData9582 : TypedTerm cData8933 cData4 :=
  (.snd cData9576)

def cData9583 : TypedTerm cData8933 cData4 :=
  (.star cData9582)

def cData9584 : TypedTerm cData8933 cData4 :=
  (.snd cData9579)

def cData9585 : TypedTerm cData8933 cData4 :=
  (.mul cData9583 cData9584)

def cData9586 : TypedTerm cData8933 cData4 :=
  (.add cData9581 cData9585)

def cData9587 : TypedFormula cData8933 :=
  (.eq cData9586 cData9496)

def cData9588 : TypedTerm cData8933 cData4 :=
  (.mul cData9577 cData9584)

def cData9589 : TypedTerm cData8933 cData4 :=
  (.mul cData9582 cData9580)

def cData9590 : TypedTerm cData8933 cData4 :=
  (.neg cData9589)

def cData9591 : TypedTerm cData8933 cData4 :=
  (.add cData9588 cData9590)

def cData9592 : TypedTerm cData8933 cData4 :=
  (.fst cData9574)

def cData9593 : TypedFormula cData8933 :=
  (.eq cData9591 cData9592)

def cData9594 : TypedFormula cData8933 :=
  (.conj cData9587 cData9593)

def cData9595 : TypedTerm cData8934 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9596 : TypedTerm cData8934 cData11 :=
  (.snd cData9595)

def cData9597 : TypedTerm cData8934 cData10 :=
  (.snd cData9596)

def cData9598 : TypedTerm cData8934 cData5 :=
  (.fst cData9597)

def cData9599 : TypedTerm cData8934 cData4 :=
  (.fst cData9598)

def cData9600 : TypedTerm cData8934 cData4 :=
  (.star cData9599)

def cData9601 : TypedTerm cData8934 cData5 :=
  (.bound .zero)

def cData9602 : TypedTerm cData8934 cData4 :=
  (.fst cData9601)

def cData9603 : TypedTerm cData8934 cData4 :=
  (.mul cData9600 cData9602)

def cData9604 : TypedTerm cData8934 cData4 :=
  (.snd cData9598)

def cData9605 : TypedTerm cData8934 cData4 :=
  (.star cData9604)

def cData9606 : TypedTerm cData8934 cData4 :=
  (.snd cData9601)

def cData9607 : TypedTerm cData8934 cData4 :=
  (.mul cData9605 cData9606)

def cData9608 : TypedTerm cData8934 cData4 :=
  (.add cData9603 cData9607)

def cData9609 : TypedTerm cData8934 cData4 :=
  .zero

def cData9610 : TypedFormula cData8934 :=
  (.eq cData9608 cData9609)

def cData9611 : TypedTerm cData8934 cData4 :=
  (.mul cData9599 cData9606)

def cData9612 : TypedTerm cData8934 cData4 :=
  (.mul cData9604 cData9602)

def cData9613 : TypedTerm cData8934 cData4 :=
  (.neg cData9612)

def cData9614 : TypedTerm cData8934 cData4 :=
  (.add cData9611 cData9613)

def cData9615 : TypedTerm cData8934 cData4 :=
  (.fst cData9596)

def cData9616 : TypedFormula cData8934 :=
  (.eq cData9614 cData9615)

def cData9617 : TypedFormula cData8934 :=
  (.conj cData9610 cData9616)

def cData9618 : TypedTerm cData8934 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9619 : TypedFormula cData8934 :=
  (.eq cData9601 cData9618)

def cData9620 : TypedFormula cData8934 :=
  (.imp cData9617 cData9619)

def cData9621 : TypedFormula cData8933 :=
  (.all cData5 cData9620)

def cData9622 : TypedFormula cData8933 :=
  (.conj cData9594 cData9621)

def cData9623 : TypedTerm cData9533 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9624 : TypedTerm cData9533 cData11 :=
  (.snd cData9623)

def cData9625 : TypedTerm cData9533 cData10 :=
  (.snd cData9624)

def cData9626 : TypedTerm cData9533 cData9 :=
  (.snd cData9625)

def cData9627 : TypedTerm cData9533 cData6 :=
  (.app cData9626 cData9538)

def cData9628 : TypedTerm cData9542 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData9629 : TypedTerm cData9542 cData4 :=
  (.ite cData9628 cData9560 cData9565)

def cData9630 : TypedTerm cData9542 cData4 :=
  (.mul cData9544 cData9629)

def cData9631 : TypedTerm cData9540 cData4 :=
  (.sum cData9541 cData9630)

def cData9632 : TypedTerm cData9533 cData6 :=
  (.lam cData9631)

def cData9633 : TypedFormula cData9533 :=
  (.eq cData9627 cData9632)

def cData9634 : TypedFormula cData9532 :=
  (.ex cData16 cData9633)

def cData9635 : TypedFormula cData8933 :=
  (.all cData8 cData9634)

def cData9636 : TypedTerm cData8933 cData7 :=
  (.fst cData9573)

def cData9637 : TypedTerm cData8935 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData9638 : TypedTerm cData8935 cData4 :=
  (.ite cData9637 cData9512 cData9517)

def cData9639 : TypedTerm cData8934 cData6 :=
  (.lam cData9638)

def cData9640 : TypedTerm cData8933 cData7 :=
  (.lam cData9639)

def cData9641 : TypedFormula cData8933 :=
  (.eq cData9636 cData9640)

def cData9642 : TypedTerm cData8933 cData4 :=
  (.star cData9592)

def cData9643 : TypedTerm cData8933 cData4 :=
  (.mul cData9642 cData9592)

def cData9644 : TypedFormula cData8933 :=
  (.eq cData9643 cData9524)

def cData9645 : TypedTerm cData8933 cData4 :=
  (.mul cData9578 cData9577)

def cData9646 : TypedTerm cData8933 cData4 :=
  (.mul cData9583 cData9582)

def cData9647 : TypedTerm cData8933 cData4 :=
  (.add cData9645 cData9646)

def cData9648 : TypedFormula cData8933 :=
  (.eq cData9647 cData9524)

def cData9649 : TypedFormula cData8933 :=
  (.conj cData9644 cData9648)

def cData9650 : TypedFormula cData8933 :=
  (.conj cData9641 cData9649)

def cData9651 : TypedFormula cData8933 :=
  (.conj cData9635 cData9650)

def cData9652 : List (TypedFormula cData8933) :=
  [cData9484, cData9504, cData9531, cData9572, cData9622, cData9651]

def cData9653 : TypedTerm cData9003 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData9654 : TypedTerm cData9003 cData11 :=
  (.snd cData9653)

def cData9655 : TypedTerm cData9003 cData10 :=
  (.snd cData9654)

def cData9656 : TypedTerm cData9003 cData9 :=
  (.snd cData9655)

def cData9657 : TypedTerm cData9003 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData9658 : TypedTerm cData9003 cData6 :=
  (.app cData9656 cData9657)

def cData9659 : TypedTerm cData9004 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))

def cData9660 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9661 : TypedTerm cData9660 cData15 :=
  (.bound .zero)

def cData9662 : TypedTerm cData9660 cData4 :=
  (.fst cData9661)

def cData9663 : TypedTerm cData9660 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9664 : TypedTerm cData9660 cData4 :=
  .one

def cData9665 : TypedTerm cData9660 cData5 :=
  (.bound (.succ .zero))

def cData9666 : TypedTerm cData9660 cData4 :=
  (.fst cData9665)

def cData9667 : TypedTerm cData9660 cData5 :=
  (.snd cData9661)

def cData9668 : TypedTerm cData9660 cData4 :=
  (.fst cData9667)

def cData9669 : TypedTerm cData9660 cData4 :=
  (.star cData9668)

def cData9670 : TypedTerm cData9660 cData4 :=
  (.mul cData9666 cData9669)

def cData9671 : TypedTerm cData9660 cData4 :=
  (.snd cData9665)

def cData9672 : TypedTerm cData9660 cData4 :=
  (.snd cData9667)

def cData9673 : TypedTerm cData9660 cData4 :=
  (.star cData9672)

def cData9674 : TypedTerm cData9660 cData4 :=
  (.mul cData9671 cData9673)

def cData9675 : TypedTerm cData9660 cData4 :=
  (.add cData9670 cData9674)

def cData9676 : TypedTerm cData9660 cData4 :=
  (.add cData9664 cData9675)

def cData9677 : TypedTerm cData9660 cData4 :=
  (.mul cData9676 cData9676)

def cData9678 : TypedTerm cData9660 cData4 :=
  (.mul cData9677 cData9676)

def cData9679 : TypedTerm cData9660 cData4 :=
  (.neg cData9675)

def cData9680 : TypedTerm cData9660 cData4 :=
  (.add cData9664 cData9679)

def cData9681 : TypedTerm cData9660 cData4 :=
  (.mul cData9680 cData9680)

def cData9682 : TypedTerm cData9660 cData4 :=
  (.mul cData9681 cData9680)

def cData9683 : TypedTerm cData9660 cData4 :=
  (.inv cData9682)

def cData9684 : TypedTerm cData9660 cData4 :=
  (.ite cData9663 cData9678 cData9683)

def cData9685 : TypedTerm cData9660 cData4 :=
  (.mul cData9662 cData9684)

def cData9686 : TypedTerm cData9004 cData4 :=
  (.sum cData9659 cData9685)

def cData9687 : TypedTerm cData9003 cData6 :=
  (.lam cData9686)

def cData9688 : TypedFormula cData9003 :=
  (.eq cData9658 cData9687)

def cData9689 : TypedTerm cData9003 cData5 :=
  (.fst cData9655)

def cData9690 : TypedTerm cData9003 cData4 :=
  (.fst cData9689)

def cData9691 : TypedTerm cData9003 cData4 :=
  (.star cData9690)

def cData9692 : TypedTerm cData9003 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData9693 : TypedTerm cData9003 cData4 :=
  (.fst cData9692)

def cData9694 : TypedTerm cData9003 cData4 :=
  (.mul cData9691 cData9693)

def cData9695 : TypedTerm cData9003 cData4 :=
  (.snd cData9689)

def cData9696 : TypedTerm cData9003 cData4 :=
  (.star cData9695)

def cData9697 : TypedTerm cData9003 cData4 :=
  (.snd cData9692)

def cData9698 : TypedTerm cData9003 cData4 :=
  (.mul cData9696 cData9697)

def cData9699 : TypedTerm cData9003 cData4 :=
  (.add cData9694 cData9698)

def cData9700 : TypedTerm cData9003 cData4 :=
  .zero

def cData9701 : TypedFormula cData9003 :=
  (.eq cData9699 cData9700)

def cData9702 : TypedTerm cData9003 cData4 :=
  (.mul cData9690 cData9697)

def cData9703 : TypedTerm cData9003 cData4 :=
  (.mul cData9695 cData9693)

def cData9704 : TypedTerm cData9003 cData4 :=
  (.neg cData9703)

def cData9705 : TypedTerm cData9003 cData4 :=
  (.add cData9702 cData9704)

def cData9706 : TypedTerm cData9003 cData4 :=
  (.fst cData9654)

def cData9707 : TypedFormula cData9003 :=
  (.eq cData9705 cData9706)

def cData9708 : TypedFormula cData9003 :=
  (.conj cData9701 cData9707)

def cData9709 : TypedTerm cData9003 cData7 :=
  (.fst cData9653)

def cData9710 : TypedTerm cData9005 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9711 : TypedTerm cData9005 cData4 :=
  (.mul cData9009 cData9053)

def cData9712 : TypedTerm cData9005 cData4 :=
  (.mul cData9027 cData9056)

def cData9713 : TypedTerm cData9005 cData4 :=
  (.add cData9711 cData9712)

def cData9714 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9713)

def cData9715 : TypedTerm cData9005 cData4 :=
  (.mul cData9714 cData9714)

def cData9716 : TypedTerm cData9005 cData4 :=
  (.mul cData9715 cData9714)

def cData9717 : TypedTerm cData9005 cData4 :=
  (.neg cData9713)

def cData9718 : TypedTerm cData9005 cData4 :=
  (.add cData9007 cData9717)

def cData9719 : TypedTerm cData9005 cData4 :=
  (.mul cData9718 cData9718)

def cData9720 : TypedTerm cData9005 cData4 :=
  (.mul cData9719 cData9718)

def cData9721 : TypedTerm cData9005 cData4 :=
  (.inv cData9720)

def cData9722 : TypedTerm cData9005 cData4 :=
  (.ite cData9710 cData9716 cData9721)

def cData9723 : TypedTerm cData9004 cData6 :=
  (.lam cData9722)

def cData9724 : TypedTerm cData9003 cData7 :=
  (.lam cData9723)

def cData9725 : TypedFormula cData9003 :=
  (.eq cData9709 cData9724)

def cData9726 : TypedTerm cData9003 cData4 :=
  (.star cData9706)

def cData9727 : TypedTerm cData9003 cData4 :=
  (.mul cData9726 cData9706)

def cData9728 : TypedTerm cData9003 cData4 :=
  .one

def cData9729 : TypedFormula cData9003 :=
  (.eq cData9727 cData9728)

def cData9730 : TypedTerm cData9003 cData4 :=
  (.mul cData9691 cData9690)

def cData9731 : TypedTerm cData9003 cData4 :=
  (.mul cData9696 cData9695)

def cData9732 : TypedTerm cData9003 cData4 :=
  (.add cData9730 cData9731)

def cData9733 : TypedFormula cData9003 :=
  (.eq cData9732 cData9728)

def cData9734 : TypedFormula cData9003 :=
  (.conj cData9729 cData9733)

def cData9735 : TypedFormula cData9003 :=
  (.conj cData9725 cData9734)

def cData9736 : List Ty :=
  [cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9737 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9738 : TypedTerm cData9737 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9739 : TypedTerm cData9737 cData11 :=
  (.snd cData9738)

def cData9740 : TypedTerm cData9737 cData10 :=
  (.snd cData9739)

def cData9741 : TypedTerm cData9737 cData9 :=
  (.snd cData9740)

def cData9742 : TypedTerm cData9737 cData8 :=
  (.bound (.succ .zero))

def cData9743 : TypedTerm cData9737 cData6 :=
  (.app cData9741 cData9742)

def cData9744 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9745 : TypedTerm cData9744 cData16 :=
  (.bound (.succ .zero))

def cData9746 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9747 : TypedTerm cData9746 cData15 :=
  (.bound .zero)

def cData9748 : TypedTerm cData9746 cData4 :=
  (.fst cData9747)

def cData9749 : TypedTerm cData9746 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData9750 : TypedTerm cData9746 cData4 :=
  .one

def cData9751 : TypedTerm cData9746 cData5 :=
  (.bound (.succ .zero))

def cData9752 : TypedTerm cData9746 cData4 :=
  (.fst cData9751)

def cData9753 : TypedTerm cData9746 cData5 :=
  (.snd cData9747)

def cData9754 : TypedTerm cData9746 cData4 :=
  (.fst cData9753)

def cData9755 : TypedTerm cData9746 cData4 :=
  (.star cData9754)

def cData9756 : TypedTerm cData9746 cData4 :=
  (.mul cData9752 cData9755)

def cData9757 : TypedTerm cData9746 cData4 :=
  (.snd cData9751)

def cData9758 : TypedTerm cData9746 cData4 :=
  (.snd cData9753)

def cData9759 : TypedTerm cData9746 cData4 :=
  (.star cData9758)

def cData9760 : TypedTerm cData9746 cData4 :=
  (.mul cData9757 cData9759)

def cData9761 : TypedTerm cData9746 cData4 :=
  (.add cData9756 cData9760)

def cData9762 : TypedTerm cData9746 cData4 :=
  (.add cData9750 cData9761)

def cData9763 : TypedTerm cData9746 cData4 :=
  (.mul cData9762 cData9762)

def cData9764 : TypedTerm cData9746 cData4 :=
  (.mul cData9763 cData9762)

def cData9765 : TypedTerm cData9746 cData4 :=
  (.neg cData9761)

def cData9766 : TypedTerm cData9746 cData4 :=
  (.add cData9750 cData9765)

def cData9767 : TypedTerm cData9746 cData4 :=
  (.mul cData9766 cData9766)

def cData9768 : TypedTerm cData9746 cData4 :=
  (.mul cData9767 cData9766)

def cData9769 : TypedTerm cData9746 cData4 :=
  (.inv cData9768)

def cData9770 : TypedTerm cData9746 cData4 :=
  (.ite cData9749 cData9764 cData9769)

def cData9771 : TypedTerm cData9746 cData4 :=
  (.mul cData9748 cData9770)

def cData9772 : TypedTerm cData9744 cData4 :=
  (.sum cData9745 cData9771)

def cData9773 : TypedTerm cData9737 cData6 :=
  (.lam cData9772)

def cData9774 : TypedFormula cData9737 :=
  (.eq cData9743 cData9773)

def cData9775 : TypedFormula cData9736 :=
  (.ex cData16 cData9774)

def cData9776 : TypedFormula cData9003 :=
  (.all cData8 cData9775)

def cData9777 : TypedTerm cData9003 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9778 : TypedTerm cData9003 cData11 :=
  (.snd cData9777)

def cData9779 : TypedTerm cData9003 cData10 :=
  (.snd cData9778)

def cData9780 : TypedTerm cData9003 cData5 :=
  (.fst cData9779)

def cData9781 : TypedTerm cData9003 cData4 :=
  (.fst cData9780)

def cData9782 : TypedTerm cData9003 cData4 :=
  (.star cData9781)

def cData9783 : TypedTerm cData9003 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData9784 : TypedTerm cData9003 cData4 :=
  (.fst cData9783)

def cData9785 : TypedTerm cData9003 cData4 :=
  (.mul cData9782 cData9784)

def cData9786 : TypedTerm cData9003 cData4 :=
  (.snd cData9780)

def cData9787 : TypedTerm cData9003 cData4 :=
  (.star cData9786)

def cData9788 : TypedTerm cData9003 cData4 :=
  (.snd cData9783)

def cData9789 : TypedTerm cData9003 cData4 :=
  (.mul cData9787 cData9788)

def cData9790 : TypedTerm cData9003 cData4 :=
  (.add cData9785 cData9789)

def cData9791 : TypedFormula cData9003 :=
  (.eq cData9790 cData9700)

def cData9792 : TypedTerm cData9003 cData4 :=
  (.mul cData9781 cData9788)

def cData9793 : TypedTerm cData9003 cData4 :=
  (.mul cData9786 cData9784)

def cData9794 : TypedTerm cData9003 cData4 :=
  (.neg cData9793)

def cData9795 : TypedTerm cData9003 cData4 :=
  (.add cData9792 cData9794)

def cData9796 : TypedTerm cData9003 cData4 :=
  (.fst cData9778)

def cData9797 : TypedFormula cData9003 :=
  (.eq cData9795 cData9796)

def cData9798 : TypedFormula cData9003 :=
  (.conj cData9791 cData9797)

def cData9799 : TypedTerm cData9004 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9800 : TypedTerm cData9004 cData11 :=
  (.snd cData9799)

def cData9801 : TypedTerm cData9004 cData10 :=
  (.snd cData9800)

def cData9802 : TypedTerm cData9004 cData5 :=
  (.fst cData9801)

def cData9803 : TypedTerm cData9004 cData4 :=
  (.fst cData9802)

def cData9804 : TypedTerm cData9004 cData4 :=
  (.star cData9803)

def cData9805 : TypedTerm cData9004 cData5 :=
  (.bound .zero)

def cData9806 : TypedTerm cData9004 cData4 :=
  (.fst cData9805)

def cData9807 : TypedTerm cData9004 cData4 :=
  (.mul cData9804 cData9806)

def cData9808 : TypedTerm cData9004 cData4 :=
  (.snd cData9802)

def cData9809 : TypedTerm cData9004 cData4 :=
  (.star cData9808)

def cData9810 : TypedTerm cData9004 cData4 :=
  (.snd cData9805)

def cData9811 : TypedTerm cData9004 cData4 :=
  (.mul cData9809 cData9810)

def cData9812 : TypedTerm cData9004 cData4 :=
  (.add cData9807 cData9811)

def cData9813 : TypedTerm cData9004 cData4 :=
  .zero

def cData9814 : TypedFormula cData9004 :=
  (.eq cData9812 cData9813)

def cData9815 : TypedTerm cData9004 cData4 :=
  (.mul cData9803 cData9810)

def cData9816 : TypedTerm cData9004 cData4 :=
  (.mul cData9808 cData9806)

def cData9817 : TypedTerm cData9004 cData4 :=
  (.neg cData9816)

def cData9818 : TypedTerm cData9004 cData4 :=
  (.add cData9815 cData9817)

def cData9819 : TypedTerm cData9004 cData4 :=
  (.fst cData9800)

def cData9820 : TypedFormula cData9004 :=
  (.eq cData9818 cData9819)

def cData9821 : TypedFormula cData9004 :=
  (.conj cData9814 cData9820)

def cData9822 : TypedTerm cData9004 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9823 : TypedFormula cData9004 :=
  (.eq cData9805 cData9822)

def cData9824 : TypedFormula cData9004 :=
  (.imp cData9821 cData9823)

def cData9825 : TypedFormula cData9003 :=
  (.all cData5 cData9824)

def cData9826 : TypedFormula cData9003 :=
  (.conj cData9798 cData9825)

def cData9827 : TypedTerm cData9737 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData9828 : TypedTerm cData9737 cData11 :=
  (.snd cData9827)

def cData9829 : TypedTerm cData9737 cData10 :=
  (.snd cData9828)

def cData9830 : TypedTerm cData9737 cData9 :=
  (.snd cData9829)

def cData9831 : TypedTerm cData9737 cData6 :=
  (.app cData9830 cData9742)

def cData9832 : TypedTerm cData9746 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData9833 : TypedTerm cData9746 cData4 :=
  (.ite cData9832 cData9764 cData9769)

def cData9834 : TypedTerm cData9746 cData4 :=
  (.mul cData9748 cData9833)

def cData9835 : TypedTerm cData9744 cData4 :=
  (.sum cData9745 cData9834)

def cData9836 : TypedTerm cData9737 cData6 :=
  (.lam cData9835)

def cData9837 : TypedFormula cData9737 :=
  (.eq cData9831 cData9836)

def cData9838 : TypedFormula cData9736 :=
  (.ex cData16 cData9837)

def cData9839 : TypedFormula cData9003 :=
  (.all cData8 cData9838)

def cData9840 : TypedTerm cData9003 cData7 :=
  (.fst cData9777)

def cData9841 : TypedTerm cData9005 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData9842 : TypedTerm cData9005 cData4 :=
  (.ite cData9841 cData9716 cData9721)

def cData9843 : TypedTerm cData9004 cData6 :=
  (.lam cData9842)

def cData9844 : TypedTerm cData9003 cData7 :=
  (.lam cData9843)

def cData9845 : TypedFormula cData9003 :=
  (.eq cData9840 cData9844)

def cData9846 : TypedTerm cData9003 cData4 :=
  (.star cData9796)

def cData9847 : TypedTerm cData9003 cData4 :=
  (.mul cData9846 cData9796)

def cData9848 : TypedFormula cData9003 :=
  (.eq cData9847 cData9728)

def cData9849 : TypedTerm cData9003 cData4 :=
  (.mul cData9782 cData9781)

def cData9850 : TypedTerm cData9003 cData4 :=
  (.mul cData9787 cData9786)

def cData9851 : TypedTerm cData9003 cData4 :=
  (.add cData9849 cData9850)

def cData9852 : TypedFormula cData9003 :=
  (.eq cData9851 cData9728)

def cData9853 : TypedFormula cData9003 :=
  (.conj cData9848 cData9852)

def cData9854 : TypedFormula cData9003 :=
  (.conj cData9845 cData9853)

def cData9855 : TypedFormula cData9003 :=
  (.conj cData9839 cData9854)

def cData9856 : List (TypedFormula cData9003) :=
  [cData9688, cData9708, cData9735, cData9776, cData9826, cData9855]

def cData9857 : TypedTerm cData9074 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData9858 : TypedTerm cData9074 cData11 :=
  (.snd cData9857)

def cData9859 : TypedTerm cData9074 cData10 :=
  (.snd cData9858)

def cData9860 : TypedTerm cData9074 cData9 :=
  (.snd cData9859)

def cData9861 : TypedTerm cData9074 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData9862 : TypedTerm cData9074 cData6 :=
  (.app cData9860 cData9861)

def cData9863 : TypedTerm cData9075 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

def cData9864 : List Ty :=
  [cData15, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9865 : TypedTerm cData9864 cData15 :=
  (.bound .zero)

def cData9866 : TypedTerm cData9864 cData4 :=
  (.fst cData9865)

def cData9867 : TypedTerm cData9864 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9868 : TypedTerm cData9864 cData4 :=
  .one

def cData9869 : TypedTerm cData9864 cData5 :=
  (.bound (.succ .zero))

def cData9870 : TypedTerm cData9864 cData4 :=
  (.fst cData9869)

def cData9871 : TypedTerm cData9864 cData5 :=
  (.snd cData9865)

def cData9872 : TypedTerm cData9864 cData4 :=
  (.fst cData9871)

def cData9873 : TypedTerm cData9864 cData4 :=
  (.star cData9872)

def cData9874 : TypedTerm cData9864 cData4 :=
  (.mul cData9870 cData9873)

def cData9875 : TypedTerm cData9864 cData4 :=
  (.snd cData9869)

def cData9876 : TypedTerm cData9864 cData4 :=
  (.snd cData9871)

def cData9877 : TypedTerm cData9864 cData4 :=
  (.star cData9876)

def cData9878 : TypedTerm cData9864 cData4 :=
  (.mul cData9875 cData9877)

def cData9879 : TypedTerm cData9864 cData4 :=
  (.add cData9874 cData9878)

def cData9880 : TypedTerm cData9864 cData4 :=
  (.add cData9868 cData9879)

def cData9881 : TypedTerm cData9864 cData4 :=
  (.mul cData9880 cData9880)

def cData9882 : TypedTerm cData9864 cData4 :=
  (.mul cData9881 cData9880)

def cData9883 : TypedTerm cData9864 cData4 :=
  (.neg cData9879)

def cData9884 : TypedTerm cData9864 cData4 :=
  (.add cData9868 cData9883)

def cData9885 : TypedTerm cData9864 cData4 :=
  (.mul cData9884 cData9884)

def cData9886 : TypedTerm cData9864 cData4 :=
  (.mul cData9885 cData9884)

def cData9887 : TypedTerm cData9864 cData4 :=
  (.inv cData9886)

def cData9888 : TypedTerm cData9864 cData4 :=
  (.ite cData9867 cData9882 cData9887)

def cData9889 : TypedTerm cData9864 cData4 :=
  (.mul cData9866 cData9888)

def cData9890 : TypedTerm cData9075 cData4 :=
  (.sum cData9863 cData9889)

def cData9891 : TypedTerm cData9074 cData6 :=
  (.lam cData9890)

def cData9892 : TypedFormula cData9074 :=
  (.eq cData9862 cData9891)

def cData9893 : TypedTerm cData9074 cData5 :=
  (.fst cData9859)

def cData9894 : TypedTerm cData9074 cData4 :=
  (.fst cData9893)

def cData9895 : TypedTerm cData9074 cData4 :=
  (.star cData9894)

def cData9896 : TypedTerm cData9074 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData9897 : TypedTerm cData9074 cData4 :=
  (.fst cData9896)

def cData9898 : TypedTerm cData9074 cData4 :=
  (.mul cData9895 cData9897)

def cData9899 : TypedTerm cData9074 cData4 :=
  (.snd cData9893)

def cData9900 : TypedTerm cData9074 cData4 :=
  (.star cData9899)

def cData9901 : TypedTerm cData9074 cData4 :=
  (.snd cData9896)

def cData9902 : TypedTerm cData9074 cData4 :=
  (.mul cData9900 cData9901)

def cData9903 : TypedTerm cData9074 cData4 :=
  (.add cData9898 cData9902)

def cData9904 : TypedTerm cData9074 cData4 :=
  .zero

def cData9905 : TypedFormula cData9074 :=
  (.eq cData9903 cData9904)

def cData9906 : TypedTerm cData9074 cData4 :=
  (.mul cData9894 cData9901)

def cData9907 : TypedTerm cData9074 cData4 :=
  (.mul cData9899 cData9897)

def cData9908 : TypedTerm cData9074 cData4 :=
  (.neg cData9907)

def cData9909 : TypedTerm cData9074 cData4 :=
  (.add cData9906 cData9908)

def cData9910 : TypedTerm cData9074 cData4 :=
  (.fst cData9858)

def cData9911 : TypedFormula cData9074 :=
  (.eq cData9909 cData9910)

def cData9912 : TypedFormula cData9074 :=
  (.conj cData9905 cData9911)

def cData9913 : TypedTerm cData9074 cData7 :=
  (.fst cData9857)

def cData9914 : TypedTerm cData9076 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9915 : TypedTerm cData9076 cData4 :=
  (.mul cData9080 cData9124)

def cData9916 : TypedTerm cData9076 cData4 :=
  (.mul cData9098 cData9127)

def cData9917 : TypedTerm cData9076 cData4 :=
  (.add cData9915 cData9916)

def cData9918 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9917)

def cData9919 : TypedTerm cData9076 cData4 :=
  (.mul cData9918 cData9918)

def cData9920 : TypedTerm cData9076 cData4 :=
  (.mul cData9919 cData9918)

def cData9921 : TypedTerm cData9076 cData4 :=
  (.neg cData9917)

def cData9922 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9921)

def cData9923 : TypedTerm cData9076 cData4 :=
  (.mul cData9922 cData9922)

def cData9924 : TypedTerm cData9076 cData4 :=
  (.mul cData9923 cData9922)

def cData9925 : TypedTerm cData9076 cData4 :=
  (.inv cData9924)

def cData9926 : TypedTerm cData9076 cData4 :=
  (.ite cData9914 cData9920 cData9925)

def cData9927 : TypedTerm cData9075 cData6 :=
  (.lam cData9926)

def cData9928 : TypedTerm cData9074 cData7 :=
  (.lam cData9927)

def cData9929 : TypedFormula cData9074 :=
  (.eq cData9913 cData9928)

def cData9930 : TypedTerm cData9074 cData4 :=
  (.star cData9910)

def cData9931 : TypedTerm cData9074 cData4 :=
  (.mul cData9930 cData9910)

def cData9932 : TypedTerm cData9074 cData4 :=
  .one

def cData9933 : TypedFormula cData9074 :=
  (.eq cData9931 cData9932)

def cData9934 : TypedTerm cData9074 cData4 :=
  (.mul cData9895 cData9894)

def cData9935 : TypedTerm cData9074 cData4 :=
  (.mul cData9900 cData9899)

def cData9936 : TypedTerm cData9074 cData4 :=
  (.add cData9934 cData9935)

def cData9937 : TypedFormula cData9074 :=
  (.eq cData9936 cData9932)

def cData9938 : TypedFormula cData9074 :=
  (.conj cData9933 cData9937)

def cData9939 : TypedFormula cData9074 :=
  (.conj cData9929 cData9938)

def cData9940 : List Ty :=
  [cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9941 : List Ty :=
  [cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9942 : TypedTerm cData9941 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9943 : TypedTerm cData9941 cData11 :=
  (.snd cData9942)

def cData9944 : TypedTerm cData9941 cData10 :=
  (.snd cData9943)

def cData9945 : TypedTerm cData9941 cData9 :=
  (.snd cData9944)

def cData9946 : TypedTerm cData9941 cData8 :=
  (.bound (.succ .zero))

def cData9947 : TypedTerm cData9941 cData6 :=
  (.app cData9945 cData9946)

def cData9948 : List Ty :=
  [cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9949 : TypedTerm cData9948 cData16 :=
  (.bound (.succ .zero))

def cData9950 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9951 : TypedTerm cData9950 cData15 :=
  (.bound .zero)

def cData9952 : TypedTerm cData9950 cData4 :=
  (.fst cData9951)

def cData9953 : TypedTerm cData9950 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData9954 : TypedTerm cData9950 cData4 :=
  .one

def cData9955 : TypedTerm cData9950 cData5 :=
  (.bound (.succ .zero))

def cData9956 : TypedTerm cData9950 cData4 :=
  (.fst cData9955)

def cData9957 : TypedTerm cData9950 cData5 :=
  (.snd cData9951)

def cData9958 : TypedTerm cData9950 cData4 :=
  (.fst cData9957)

def cData9959 : TypedTerm cData9950 cData4 :=
  (.star cData9958)

def cData9960 : TypedTerm cData9950 cData4 :=
  (.mul cData9956 cData9959)

def cData9961 : TypedTerm cData9950 cData4 :=
  (.snd cData9955)

def cData9962 : TypedTerm cData9950 cData4 :=
  (.snd cData9957)

def cData9963 : TypedTerm cData9950 cData4 :=
  (.star cData9962)

def cData9964 : TypedTerm cData9950 cData4 :=
  (.mul cData9961 cData9963)

def cData9965 : TypedTerm cData9950 cData4 :=
  (.add cData9960 cData9964)

def cData9966 : TypedTerm cData9950 cData4 :=
  (.add cData9954 cData9965)

def cData9967 : TypedTerm cData9950 cData4 :=
  (.mul cData9966 cData9966)

def cData9968 : TypedTerm cData9950 cData4 :=
  (.mul cData9967 cData9966)

def cData9969 : TypedTerm cData9950 cData4 :=
  (.neg cData9965)

def cData9970 : TypedTerm cData9950 cData4 :=
  (.add cData9954 cData9969)

def cData9971 : TypedTerm cData9950 cData4 :=
  (.mul cData9970 cData9970)

def cData9972 : TypedTerm cData9950 cData4 :=
  (.mul cData9971 cData9970)

def cData9973 : TypedTerm cData9950 cData4 :=
  (.inv cData9972)

def cData9974 : TypedTerm cData9950 cData4 :=
  (.ite cData9953 cData9968 cData9973)

def cData9975 : TypedTerm cData9950 cData4 :=
  (.mul cData9952 cData9974)

def cData9976 : TypedTerm cData9948 cData4 :=
  (.sum cData9949 cData9975)

def cData9977 : TypedTerm cData9941 cData6 :=
  (.lam cData9976)

def cData9978 : TypedFormula cData9941 :=
  (.eq cData9947 cData9977)

def cData9979 : TypedFormula cData9940 :=
  (.ex cData16 cData9978)

def cData9980 : TypedFormula cData9074 :=
  (.all cData8 cData9979)

def cData9981 : TypedTerm cData9074 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData9982 : TypedTerm cData9074 cData11 :=
  (.snd cData9981)

def cData9983 : TypedTerm cData9074 cData10 :=
  (.snd cData9982)

def cData9984 : TypedTerm cData9074 cData5 :=
  (.fst cData9983)

def cData9985 : TypedTerm cData9074 cData4 :=
  (.fst cData9984)

def cData9986 : TypedTerm cData9074 cData4 :=
  (.star cData9985)

def cData9987 : TypedTerm cData9074 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData9988 : TypedTerm cData9074 cData4 :=
  (.fst cData9987)

def cData9989 : TypedTerm cData9074 cData4 :=
  (.mul cData9986 cData9988)

def cData9990 : TypedTerm cData9074 cData4 :=
  (.snd cData9984)

def cData9991 : TypedTerm cData9074 cData4 :=
  (.star cData9990)

def cData9992 : TypedTerm cData9074 cData4 :=
  (.snd cData9987)

def cData9993 : TypedTerm cData9074 cData4 :=
  (.mul cData9991 cData9992)

def cData9994 : TypedTerm cData9074 cData4 :=
  (.add cData9989 cData9993)

def cData9995 : TypedFormula cData9074 :=
  (.eq cData9994 cData9904)

def cData9996 : TypedTerm cData9074 cData4 :=
  (.mul cData9985 cData9992)

def cData9997 : TypedTerm cData9074 cData4 :=
  (.mul cData9990 cData9988)

def cData9998 : TypedTerm cData9074 cData4 :=
  (.neg cData9997)

def cData9999 : TypedTerm cData9074 cData4 :=
  (.add cData9996 cData9998)

def cData10000 : TypedTerm cData9074 cData4 :=
  (.fst cData9982)

def cData10001 : TypedFormula cData9074 :=
  (.eq cData9999 cData10000)

def cData10002 : TypedFormula cData9074 :=
  (.conj cData9995 cData10001)

def cData10003 : TypedTerm cData9075 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10004 : TypedTerm cData9075 cData11 :=
  (.snd cData10003)

def cData10005 : TypedTerm cData9075 cData10 :=
  (.snd cData10004)

def cData10006 : TypedTerm cData9075 cData5 :=
  (.fst cData10005)

def cData10007 : TypedTerm cData9075 cData4 :=
  (.fst cData10006)

def cData10008 : TypedTerm cData9075 cData4 :=
  (.star cData10007)

def cData10009 : TypedTerm cData9075 cData5 :=
  (.bound .zero)

def cData10010 : TypedTerm cData9075 cData4 :=
  (.fst cData10009)

def cData10011 : TypedTerm cData9075 cData4 :=
  (.mul cData10008 cData10010)

def cData10012 : TypedTerm cData9075 cData4 :=
  (.snd cData10006)

def cData10013 : TypedTerm cData9075 cData4 :=
  (.star cData10012)

def cData10014 : TypedTerm cData9075 cData4 :=
  (.snd cData10009)

def cData10015 : TypedTerm cData9075 cData4 :=
  (.mul cData10013 cData10014)

def cData10016 : TypedTerm cData9075 cData4 :=
  (.add cData10011 cData10015)

def cData10017 : TypedTerm cData9075 cData4 :=
  .zero

def cData10018 : TypedFormula cData9075 :=
  (.eq cData10016 cData10017)

def cData10019 : TypedTerm cData9075 cData4 :=
  (.mul cData10007 cData10014)

def cData10020 : TypedTerm cData9075 cData4 :=
  (.mul cData10012 cData10010)

def cData10021 : TypedTerm cData9075 cData4 :=
  (.neg cData10020)

def cData10022 : TypedTerm cData9075 cData4 :=
  (.add cData10019 cData10021)

def cData10023 : TypedTerm cData9075 cData4 :=
  (.fst cData10004)

def cData10024 : TypedFormula cData9075 :=
  (.eq cData10022 cData10023)

def cData10025 : TypedFormula cData9075 :=
  (.conj cData10018 cData10024)

def cData10026 : TypedTerm cData9075 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData10027 : TypedFormula cData9075 :=
  (.eq cData10009 cData10026)

def cData10028 : TypedFormula cData9075 :=
  (.imp cData10025 cData10027)

def cData10029 : TypedFormula cData9074 :=
  (.all cData5 cData10028)

def cData10030 : TypedFormula cData9074 :=
  (.conj cData10002 cData10029)

def cData10031 : TypedTerm cData9941 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10032 : TypedTerm cData9941 cData11 :=
  (.snd cData10031)

def cData10033 : TypedTerm cData9941 cData10 :=
  (.snd cData10032)

def cData10034 : TypedTerm cData9941 cData9 :=
  (.snd cData10033)

def cData10035 : TypedTerm cData9941 cData6 :=
  (.app cData10034 cData9946)

def cData10036 : TypedTerm cData9950 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData10037 : TypedTerm cData9950 cData4 :=
  (.ite cData10036 cData9968 cData9973)

def cData10038 : TypedTerm cData9950 cData4 :=
  (.mul cData9952 cData10037)

def cData10039 : TypedTerm cData9948 cData4 :=
  (.sum cData9949 cData10038)

def cData10040 : TypedTerm cData9941 cData6 :=
  (.lam cData10039)

def cData10041 : TypedFormula cData9941 :=
  (.eq cData10035 cData10040)

def cData10042 : TypedFormula cData9940 :=
  (.ex cData16 cData10041)

def cData10043 : TypedFormula cData9074 :=
  (.all cData8 cData10042)

def cData10044 : TypedTerm cData9074 cData7 :=
  (.fst cData9981)

def cData10045 : TypedTerm cData9076 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData10046 : TypedTerm cData9076 cData4 :=
  (.ite cData10045 cData9920 cData9925)

def cData10047 : TypedTerm cData9075 cData6 :=
  (.lam cData10046)

def cData10048 : TypedTerm cData9074 cData7 :=
  (.lam cData10047)

def cData10049 : TypedFormula cData9074 :=
  (.eq cData10044 cData10048)

def cData10050 : TypedTerm cData9074 cData4 :=
  (.star cData10000)

def cData10051 : TypedTerm cData9074 cData4 :=
  (.mul cData10050 cData10000)

def cData10052 : TypedFormula cData9074 :=
  (.eq cData10051 cData9932)

def cData10053 : TypedTerm cData9074 cData4 :=
  (.mul cData9986 cData9985)

def cData10054 : TypedTerm cData9074 cData4 :=
  (.mul cData9991 cData9990)

def cData10055 : TypedTerm cData9074 cData4 :=
  (.add cData10053 cData10054)

def cData10056 : TypedFormula cData9074 :=
  (.eq cData10055 cData9932)

def cData10057 : TypedFormula cData9074 :=
  (.conj cData10052 cData10056)

def cData10058 : TypedFormula cData9074 :=
  (.conj cData10049 cData10057)

def cData10059 : TypedFormula cData9074 :=
  (.conj cData10043 cData10058)

def cData10060 : List (TypedFormula cData9074) :=
  [cData9892, cData9912, cData9939, cData9980, cData10030, cData10059]

def cData10061 : TypedTerm cData9075 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData10062 : TypedTerm cData9075 cData11 :=
  (.snd cData10061)

def cData10063 : TypedTerm cData9075 cData10 :=
  (.snd cData10062)

def cData10064 : TypedTerm cData9075 cData9 :=
  (.snd cData10063)

def cData10065 : TypedTerm cData9075 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData10066 : TypedTerm cData9075 cData6 :=
  (.app cData10064 cData10065)

def cData10067 : TypedTerm cData9076 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))

def cData10068 : List Ty :=
  [cData15, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10069 : TypedTerm cData10068 cData15 :=
  (.bound .zero)

def cData10070 : TypedTerm cData10068 cData4 :=
  (.fst cData10069)

def cData10071 : TypedTerm cData10068 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10072 : TypedTerm cData10068 cData4 :=
  .one

def cData10073 : TypedTerm cData10068 cData5 :=
  (.bound (.succ .zero))

def cData10074 : TypedTerm cData10068 cData4 :=
  (.fst cData10073)

def cData10075 : TypedTerm cData10068 cData5 :=
  (.snd cData10069)

def cData10076 : TypedTerm cData10068 cData4 :=
  (.fst cData10075)

def cData10077 : TypedTerm cData10068 cData4 :=
  (.star cData10076)

def cData10078 : TypedTerm cData10068 cData4 :=
  (.mul cData10074 cData10077)

def cData10079 : TypedTerm cData10068 cData4 :=
  (.snd cData10073)

def cData10080 : TypedTerm cData10068 cData4 :=
  (.snd cData10075)

def cData10081 : TypedTerm cData10068 cData4 :=
  (.star cData10080)

def cData10082 : TypedTerm cData10068 cData4 :=
  (.mul cData10079 cData10081)

def cData10083 : TypedTerm cData10068 cData4 :=
  (.add cData10078 cData10082)

def cData10084 : TypedTerm cData10068 cData4 :=
  (.add cData10072 cData10083)

def cData10085 : TypedTerm cData10068 cData4 :=
  (.mul cData10084 cData10084)

def cData10086 : TypedTerm cData10068 cData4 :=
  (.mul cData10085 cData10084)

def cData10087 : TypedTerm cData10068 cData4 :=
  (.neg cData10083)

def cData10088 : TypedTerm cData10068 cData4 :=
  (.add cData10072 cData10087)

def cData10089 : TypedTerm cData10068 cData4 :=
  (.mul cData10088 cData10088)

def cData10090 : TypedTerm cData10068 cData4 :=
  (.mul cData10089 cData10088)

def cData10091 : TypedTerm cData10068 cData4 :=
  (.inv cData10090)

def cData10092 : TypedTerm cData10068 cData4 :=
  (.ite cData10071 cData10086 cData10091)

def cData10093 : TypedTerm cData10068 cData4 :=
  (.mul cData10070 cData10092)

def cData10094 : TypedTerm cData9076 cData4 :=
  (.sum cData10067 cData10093)

def cData10095 : TypedTerm cData9075 cData6 :=
  (.lam cData10094)

def cData10096 : TypedFormula cData9075 :=
  (.eq cData10066 cData10095)

def cData10097 : TypedTerm cData9075 cData5 :=
  (.fst cData10063)

def cData10098 : TypedTerm cData9075 cData4 :=
  (.fst cData10097)

def cData10099 : TypedTerm cData9075 cData4 :=
  (.star cData10098)

def cData10100 : TypedTerm cData9075 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData10101 : TypedTerm cData9075 cData4 :=
  (.fst cData10100)

def cData10102 : TypedTerm cData9075 cData4 :=
  (.mul cData10099 cData10101)

def cData10103 : TypedTerm cData9075 cData4 :=
  (.snd cData10097)

def cData10104 : TypedTerm cData9075 cData4 :=
  (.star cData10103)

def cData10105 : TypedTerm cData9075 cData4 :=
  (.snd cData10100)

def cData10106 : TypedTerm cData9075 cData4 :=
  (.mul cData10104 cData10105)

def cData10107 : TypedTerm cData9075 cData4 :=
  (.add cData10102 cData10106)

def cData10108 : TypedFormula cData9075 :=
  (.eq cData10107 cData10017)

def cData10109 : TypedTerm cData9075 cData4 :=
  (.mul cData10098 cData10105)

def cData10110 : TypedTerm cData9075 cData4 :=
  (.mul cData10103 cData10101)

def cData10111 : TypedTerm cData9075 cData4 :=
  (.neg cData10110)

def cData10112 : TypedTerm cData9075 cData4 :=
  (.add cData10109 cData10111)

def cData10113 : TypedTerm cData9075 cData4 :=
  (.fst cData10062)

def cData10114 : TypedFormula cData9075 :=
  (.eq cData10112 cData10113)

def cData10115 : TypedFormula cData9075 :=
  (.conj cData10108 cData10114)

def cData10116 : TypedTerm cData9075 cData7 :=
  (.fst cData10061)

def cData10117 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10118 : TypedTerm cData10117 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10119 : TypedTerm cData10117 cData4 :=
  .one

def cData10120 : TypedTerm cData10117 cData5 :=
  (.bound (.succ .zero))

def cData10121 : TypedTerm cData10117 cData4 :=
  (.fst cData10120)

def cData10122 : TypedTerm cData10117 cData5 :=
  (.bound .zero)

def cData10123 : TypedTerm cData10117 cData4 :=
  (.fst cData10122)

def cData10124 : TypedTerm cData10117 cData4 :=
  (.star cData10123)

def cData10125 : TypedTerm cData10117 cData4 :=
  (.mul cData10121 cData10124)

def cData10126 : TypedTerm cData10117 cData4 :=
  (.snd cData10120)

def cData10127 : TypedTerm cData10117 cData4 :=
  (.snd cData10122)

def cData10128 : TypedTerm cData10117 cData4 :=
  (.star cData10127)

def cData10129 : TypedTerm cData10117 cData4 :=
  (.mul cData10126 cData10128)

def cData10130 : TypedTerm cData10117 cData4 :=
  (.add cData10125 cData10129)

def cData10131 : TypedTerm cData10117 cData4 :=
  (.add cData10119 cData10130)

def cData10132 : TypedTerm cData10117 cData4 :=
  (.mul cData10131 cData10131)

def cData10133 : TypedTerm cData10117 cData4 :=
  (.mul cData10132 cData10131)

def cData10134 : TypedTerm cData10117 cData4 :=
  (.neg cData10130)

def cData10135 : TypedTerm cData10117 cData4 :=
  (.add cData10119 cData10134)

def cData10136 : TypedTerm cData10117 cData4 :=
  (.mul cData10135 cData10135)

def cData10137 : TypedTerm cData10117 cData4 :=
  (.mul cData10136 cData10135)

def cData10138 : TypedTerm cData10117 cData4 :=
  (.inv cData10137)

def cData10139 : TypedTerm cData10117 cData4 :=
  (.ite cData10118 cData10133 cData10138)

def cData10140 : TypedTerm cData9076 cData6 :=
  (.lam cData10139)

def cData10141 : TypedTerm cData9075 cData7 :=
  (.lam cData10140)

def cData10142 : TypedFormula cData9075 :=
  (.eq cData10116 cData10141)

def cData10143 : TypedTerm cData9075 cData4 :=
  (.star cData10113)

def cData10144 : TypedTerm cData9075 cData4 :=
  (.mul cData10143 cData10113)

def cData10145 : TypedTerm cData9075 cData4 :=
  .one

def cData10146 : TypedFormula cData9075 :=
  (.eq cData10144 cData10145)

def cData10147 : TypedTerm cData9075 cData4 :=
  (.mul cData10099 cData10098)

def cData10148 : TypedTerm cData9075 cData4 :=
  (.mul cData10104 cData10103)

def cData10149 : TypedTerm cData9075 cData4 :=
  (.add cData10147 cData10148)

def cData10150 : TypedFormula cData9075 :=
  (.eq cData10149 cData10145)

def cData10151 : TypedFormula cData9075 :=
  (.conj cData10146 cData10150)

def cData10152 : TypedFormula cData9075 :=
  (.conj cData10142 cData10151)

def cData10153 : List Ty :=
  [cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10154 : List Ty :=
  [cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10155 : TypedTerm cData10154 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))

def cData10156 : TypedTerm cData10154 cData11 :=
  (.snd cData10155)

def cData10157 : TypedTerm cData10154 cData10 :=
  (.snd cData10156)

def cData10158 : TypedTerm cData10154 cData9 :=
  (.snd cData10157)

def cData10159 : TypedTerm cData10154 cData8 :=
  (.bound (.succ .zero))

def cData10160 : TypedTerm cData10154 cData6 :=
  (.app cData10158 cData10159)

def cData10161 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10162 : TypedTerm cData10161 cData16 :=
  (.bound (.succ .zero))

def cData10163 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10164 : TypedTerm cData10163 cData15 :=
  (.bound .zero)

def cData10165 : TypedTerm cData10163 cData4 :=
  (.fst cData10164)

def cData10166 : TypedTerm cData10163 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData10167 : TypedTerm cData10163 cData4 :=
  .one

def cData10168 : TypedTerm cData10163 cData5 :=
  (.bound (.succ .zero))

def cData10169 : TypedTerm cData10163 cData4 :=
  (.fst cData10168)

def cData10170 : TypedTerm cData10163 cData5 :=
  (.snd cData10164)

def cData10171 : TypedTerm cData10163 cData4 :=
  (.fst cData10170)

def cData10172 : TypedTerm cData10163 cData4 :=
  (.star cData10171)

def cData10173 : TypedTerm cData10163 cData4 :=
  (.mul cData10169 cData10172)

def cData10174 : TypedTerm cData10163 cData4 :=
  (.snd cData10168)

def cData10175 : TypedTerm cData10163 cData4 :=
  (.snd cData10170)

def cData10176 : TypedTerm cData10163 cData4 :=
  (.star cData10175)

def cData10177 : TypedTerm cData10163 cData4 :=
  (.mul cData10174 cData10176)

def cData10178 : TypedTerm cData10163 cData4 :=
  (.add cData10173 cData10177)

def cData10179 : TypedTerm cData10163 cData4 :=
  (.add cData10167 cData10178)

def cData10180 : TypedTerm cData10163 cData4 :=
  (.mul cData10179 cData10179)

def cData10181 : TypedTerm cData10163 cData4 :=
  (.mul cData10180 cData10179)

def cData10182 : TypedTerm cData10163 cData4 :=
  (.neg cData10178)

def cData10183 : TypedTerm cData10163 cData4 :=
  (.add cData10167 cData10182)

def cData10184 : TypedTerm cData10163 cData4 :=
  (.mul cData10183 cData10183)

def cData10185 : TypedTerm cData10163 cData4 :=
  (.mul cData10184 cData10183)

def cData10186 : TypedTerm cData10163 cData4 :=
  (.inv cData10185)

def cData10187 : TypedTerm cData10163 cData4 :=
  (.ite cData10166 cData10181 cData10186)

def cData10188 : TypedTerm cData10163 cData4 :=
  (.mul cData10165 cData10187)

def cData10189 : TypedTerm cData10161 cData4 :=
  (.sum cData10162 cData10188)

def cData10190 : TypedTerm cData10154 cData6 :=
  (.lam cData10189)

def cData10191 : TypedFormula cData10154 :=
  (.eq cData10160 cData10190)

def cData10192 : TypedFormula cData10153 :=
  (.ex cData16 cData10191)

def cData10193 : TypedFormula cData9075 :=
  (.all cData8 cData10192)

def cData10194 : TypedTerm cData9075 cData4 :=
  (.fst cData10026)

def cData10195 : TypedTerm cData9075 cData4 :=
  (.mul cData10008 cData10194)

def cData10196 : TypedTerm cData9075 cData4 :=
  (.snd cData10026)

def cData10197 : TypedTerm cData9075 cData4 :=
  (.mul cData10013 cData10196)

def cData10198 : TypedTerm cData9075 cData4 :=
  (.add cData10195 cData10197)

def cData10199 : TypedFormula cData9075 :=
  (.eq cData10198 cData10017)

def cData10200 : TypedTerm cData9075 cData4 :=
  (.mul cData10007 cData10196)

def cData10201 : TypedTerm cData9075 cData4 :=
  (.mul cData10012 cData10194)

def cData10202 : TypedTerm cData9075 cData4 :=
  (.neg cData10201)

def cData10203 : TypedTerm cData9075 cData4 :=
  (.add cData10200 cData10202)

def cData10204 : TypedFormula cData9075 :=
  (.eq cData10203 cData10023)

def cData10205 : TypedFormula cData9075 :=
  (.conj cData10199 cData10204)

def cData10206 : TypedTerm cData9076 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10207 : TypedTerm cData9076 cData11 :=
  (.snd cData10206)

def cData10208 : TypedTerm cData9076 cData10 :=
  (.snd cData10207)

def cData10209 : TypedTerm cData9076 cData5 :=
  (.fst cData10208)

def cData10210 : TypedTerm cData9076 cData4 :=
  (.fst cData10209)

def cData10211 : TypedTerm cData9076 cData4 :=
  (.star cData10210)

def cData10212 : TypedTerm cData9076 cData4 :=
  (.mul cData10211 cData9083)

def cData10213 : TypedTerm cData9076 cData4 :=
  (.snd cData10209)

def cData10214 : TypedTerm cData9076 cData4 :=
  (.star cData10213)

def cData10215 : TypedTerm cData9076 cData4 :=
  (.mul cData10214 cData9086)

def cData10216 : TypedTerm cData9076 cData4 :=
  (.add cData10212 cData10215)

def cData10217 : TypedTerm cData9076 cData4 :=
  .zero

def cData10218 : TypedFormula cData9076 :=
  (.eq cData10216 cData10217)

def cData10219 : TypedTerm cData9076 cData4 :=
  (.mul cData10210 cData9086)

def cData10220 : TypedTerm cData9076 cData4 :=
  (.mul cData10213 cData9083)

def cData10221 : TypedTerm cData9076 cData4 :=
  (.neg cData10220)

def cData10222 : TypedTerm cData9076 cData4 :=
  (.add cData10219 cData10221)

def cData10223 : TypedTerm cData9076 cData4 :=
  (.fst cData10207)

def cData10224 : TypedFormula cData9076 :=
  (.eq cData10222 cData10223)

def cData10225 : TypedFormula cData9076 :=
  (.conj cData10218 cData10224)

def cData10226 : TypedTerm cData9076 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10227 : TypedFormula cData9076 :=
  (.eq cData9082 cData10226)

def cData10228 : TypedFormula cData9076 :=
  (.imp cData10225 cData10227)

def cData10229 : TypedFormula cData9075 :=
  (.all cData5 cData10228)

def cData10230 : TypedFormula cData9075 :=
  (.conj cData10205 cData10229)

def cData10231 : TypedTerm cData10154 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData10232 : TypedTerm cData10154 cData11 :=
  (.snd cData10231)

def cData10233 : TypedTerm cData10154 cData10 :=
  (.snd cData10232)

def cData10234 : TypedTerm cData10154 cData9 :=
  (.snd cData10233)

def cData10235 : TypedTerm cData10154 cData6 :=
  (.app cData10234 cData10159)

def cData10236 : TypedTerm cData10163 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))

def cData10237 : TypedTerm cData10163 cData4 :=
  (.ite cData10236 cData10181 cData10186)

def cData10238 : TypedTerm cData10163 cData4 :=
  (.mul cData10165 cData10237)

def cData10239 : TypedTerm cData10161 cData4 :=
  (.sum cData10162 cData10238)

def cData10240 : TypedTerm cData10154 cData6 :=
  (.lam cData10239)

def cData10241 : TypedFormula cData10154 :=
  (.eq cData10235 cData10240)

def cData10242 : TypedFormula cData10153 :=
  (.ex cData16 cData10241)

def cData10243 : TypedFormula cData9075 :=
  (.all cData8 cData10242)

def cData10244 : TypedTerm cData9075 cData7 :=
  (.fst cData10003)

def cData10245 : TypedTerm cData10117 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData10246 : TypedTerm cData10117 cData4 :=
  (.ite cData10245 cData10133 cData10138)

def cData10247 : TypedTerm cData9076 cData6 :=
  (.lam cData10246)

def cData10248 : TypedTerm cData9075 cData7 :=
  (.lam cData10247)

def cData10249 : TypedFormula cData9075 :=
  (.eq cData10244 cData10248)

def cData10250 : TypedTerm cData9075 cData4 :=
  (.star cData10023)

def cData10251 : TypedTerm cData9075 cData4 :=
  (.mul cData10250 cData10023)

def cData10252 : TypedFormula cData9075 :=
  (.eq cData10251 cData10145)

def cData10253 : TypedTerm cData9075 cData4 :=
  (.mul cData10008 cData10007)

def cData10254 : TypedTerm cData9075 cData4 :=
  (.mul cData10013 cData10012)

def cData10255 : TypedTerm cData9075 cData4 :=
  (.add cData10253 cData10254)

def cData10256 : TypedFormula cData9075 :=
  (.eq cData10255 cData10145)

def cData10257 : TypedFormula cData9075 :=
  (.conj cData10252 cData10256)

def cData10258 : TypedFormula cData9075 :=
  (.conj cData10249 cData10257)

def cData10259 : TypedFormula cData9075 :=
  (.conj cData10243 cData10258)

def cData10260 : List (TypedFormula cData9075) :=
  [cData10096, cData10115, cData10152, cData10193, cData10230, cData10259]

def cData10261 : TypedTerm cData9076 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData10262 : TypedTerm cData9076 cData11 :=
  (.snd cData10261)

def cData10263 : TypedTerm cData9076 cData10 :=
  (.snd cData10262)

def cData10264 : TypedTerm cData9076 cData9 :=
  (.snd cData10263)

def cData10265 : TypedTerm cData9076 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData10266 : TypedTerm cData9076 cData6 :=
  (.app cData10264 cData10265)

def cData10267 : TypedTerm cData10117 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData10268 : List Ty :=
  [cData15, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10269 : TypedTerm cData10268 cData15 :=
  (.bound .zero)

def cData10270 : TypedTerm cData10268 cData4 :=
  (.fst cData10269)

def cData10271 : TypedTerm cData10268 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10272 : TypedTerm cData10268 cData4 :=
  .one

def cData10273 : TypedTerm cData10268 cData5 :=
  (.bound (.succ .zero))

def cData10274 : TypedTerm cData10268 cData4 :=
  (.fst cData10273)

def cData10275 : TypedTerm cData10268 cData5 :=
  (.snd cData10269)

def cData10276 : TypedTerm cData10268 cData4 :=
  (.fst cData10275)

def cData10277 : TypedTerm cData10268 cData4 :=
  (.star cData10276)

def cData10278 : TypedTerm cData10268 cData4 :=
  (.mul cData10274 cData10277)

def cData10279 : TypedTerm cData10268 cData4 :=
  (.snd cData10273)

def cData10280 : TypedTerm cData10268 cData4 :=
  (.snd cData10275)

def cData10281 : TypedTerm cData10268 cData4 :=
  (.star cData10280)

def cData10282 : TypedTerm cData10268 cData4 :=
  (.mul cData10279 cData10281)

def cData10283 : TypedTerm cData10268 cData4 :=
  (.add cData10278 cData10282)

def cData10284 : TypedTerm cData10268 cData4 :=
  (.add cData10272 cData10283)

def cData10285 : TypedTerm cData10268 cData4 :=
  (.mul cData10284 cData10284)

def cData10286 : TypedTerm cData10268 cData4 :=
  (.mul cData10285 cData10284)

def cData10287 : TypedTerm cData10268 cData4 :=
  (.neg cData10283)

def cData10288 : TypedTerm cData10268 cData4 :=
  (.add cData10272 cData10287)

def cData10289 : TypedTerm cData10268 cData4 :=
  (.mul cData10288 cData10288)

def cData10290 : TypedTerm cData10268 cData4 :=
  (.mul cData10289 cData10288)

def cData10291 : TypedTerm cData10268 cData4 :=
  (.inv cData10290)

def cData10292 : TypedTerm cData10268 cData4 :=
  (.ite cData10271 cData10286 cData10291)

def cData10293 : TypedTerm cData10268 cData4 :=
  (.mul cData10270 cData10292)

def cData10294 : TypedTerm cData10117 cData4 :=
  (.sum cData10267 cData10293)

def cData10295 : TypedTerm cData9076 cData6 :=
  (.lam cData10294)

def cData10296 : TypedFormula cData9076 :=
  (.eq cData10266 cData10295)

def cData10297 : TypedTerm cData9076 cData5 :=
  (.fst cData10263)

def cData10298 : TypedTerm cData9076 cData4 :=
  (.fst cData10297)

def cData10299 : TypedTerm cData9076 cData4 :=
  (.star cData10298)

def cData10300 : TypedTerm cData9076 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData10301 : TypedTerm cData9076 cData4 :=
  (.fst cData10300)

def cData10302 : TypedTerm cData9076 cData4 :=
  (.mul cData10299 cData10301)

def cData10303 : TypedTerm cData9076 cData4 :=
  (.snd cData10297)

def cData10304 : TypedTerm cData9076 cData4 :=
  (.star cData10303)

def cData10305 : TypedTerm cData9076 cData4 :=
  (.snd cData10300)

def cData10306 : TypedTerm cData9076 cData4 :=
  (.mul cData10304 cData10305)

def cData10307 : TypedTerm cData9076 cData4 :=
  (.add cData10302 cData10306)

def cData10308 : TypedFormula cData9076 :=
  (.eq cData10307 cData10217)

def cData10309 : TypedTerm cData9076 cData4 :=
  (.mul cData10298 cData10305)

def cData10310 : TypedTerm cData9076 cData4 :=
  (.mul cData10303 cData10301)

def cData10311 : TypedTerm cData9076 cData4 :=
  (.neg cData10310)

def cData10312 : TypedTerm cData9076 cData4 :=
  (.add cData10309 cData10311)

def cData10313 : TypedTerm cData9076 cData4 :=
  (.fst cData10262)

def cData10314 : TypedFormula cData9076 :=
  (.eq cData10312 cData10313)

def cData10315 : TypedFormula cData9076 :=
  (.conj cData10308 cData10314)

def cData10316 : TypedTerm cData9076 cData7 :=
  (.fst cData10261)

def cData10317 : List Ty :=
  [cData5, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10318 : TypedTerm cData10317 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10319 : TypedTerm cData10317 cData4 :=
  .one

def cData10320 : TypedTerm cData10317 cData5 :=
  (.bound (.succ .zero))

def cData10321 : TypedTerm cData10317 cData4 :=
  (.fst cData10320)

def cData10322 : TypedTerm cData10317 cData5 :=
  (.bound .zero)

def cData10323 : TypedTerm cData10317 cData4 :=
  (.fst cData10322)

def cData10324 : TypedTerm cData10317 cData4 :=
  (.star cData10323)

def cData10325 : TypedTerm cData10317 cData4 :=
  (.mul cData10321 cData10324)

def cData10326 : TypedTerm cData10317 cData4 :=
  (.snd cData10320)

def cData10327 : TypedTerm cData10317 cData4 :=
  (.snd cData10322)

def cData10328 : TypedTerm cData10317 cData4 :=
  (.star cData10327)

def cData10329 : TypedTerm cData10317 cData4 :=
  (.mul cData10326 cData10328)

def cData10330 : TypedTerm cData10317 cData4 :=
  (.add cData10325 cData10329)

def cData10331 : TypedTerm cData10317 cData4 :=
  (.add cData10319 cData10330)

def cData10332 : TypedTerm cData10317 cData4 :=
  (.mul cData10331 cData10331)

def cData10333 : TypedTerm cData10317 cData4 :=
  (.mul cData10332 cData10331)

def cData10334 : TypedTerm cData10317 cData4 :=
  (.neg cData10330)

def cData10335 : TypedTerm cData10317 cData4 :=
  (.add cData10319 cData10334)

def cData10336 : TypedTerm cData10317 cData4 :=
  (.mul cData10335 cData10335)

def cData10337 : TypedTerm cData10317 cData4 :=
  (.mul cData10336 cData10335)

def cData10338 : TypedTerm cData10317 cData4 :=
  (.inv cData10337)

def cData10339 : TypedTerm cData10317 cData4 :=
  (.ite cData10318 cData10333 cData10338)

def cData10340 : TypedTerm cData10117 cData6 :=
  (.lam cData10339)

def cData10341 : TypedTerm cData9076 cData7 :=
  (.lam cData10340)

def cData10342 : TypedFormula cData9076 :=
  (.eq cData10316 cData10341)

def cData10343 : TypedTerm cData9076 cData4 :=
  (.star cData10313)

def cData10344 : TypedTerm cData9076 cData4 :=
  (.mul cData10343 cData10313)

def cData10345 : TypedFormula cData9076 :=
  (.eq cData10344 cData9078)

def cData10346 : TypedTerm cData9076 cData4 :=
  (.mul cData10299 cData10298)

def cData10347 : TypedTerm cData9076 cData4 :=
  (.mul cData10304 cData10303)

def cData10348 : TypedTerm cData9076 cData4 :=
  (.add cData10346 cData10347)

def cData10349 : TypedFormula cData9076 :=
  (.eq cData10348 cData9078)

def cData10350 : TypedFormula cData9076 :=
  (.conj cData10345 cData10349)

def cData10351 : TypedFormula cData9076 :=
  (.conj cData10342 cData10350)

def cData10352 : List Ty :=
  [cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10353 : List Ty :=
  [cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10354 : TypedTerm cData10353 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10355 : TypedTerm cData10353 cData11 :=
  (.snd cData10354)

def cData10356 : TypedTerm cData10353 cData10 :=
  (.snd cData10355)

def cData10357 : TypedTerm cData10353 cData9 :=
  (.snd cData10356)

def cData10358 : TypedTerm cData10353 cData8 :=
  (.bound (.succ .zero))

def cData10359 : TypedTerm cData10353 cData6 :=
  (.app cData10357 cData10358)

def cData10360 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10361 : TypedTerm cData10360 cData16 :=
  (.bound (.succ .zero))

def cData10362 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10363 : TypedTerm cData10362 cData15 :=
  (.bound .zero)

def cData10364 : TypedTerm cData10362 cData4 :=
  (.fst cData10363)

def cData10365 : TypedTerm cData10362 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData10366 : TypedTerm cData10362 cData4 :=
  .one

def cData10367 : TypedTerm cData10362 cData5 :=
  (.bound (.succ .zero))

def cData10368 : TypedTerm cData10362 cData4 :=
  (.fst cData10367)

def cData10369 : TypedTerm cData10362 cData5 :=
  (.snd cData10363)

def cData10370 : TypedTerm cData10362 cData4 :=
  (.fst cData10369)

def cData10371 : TypedTerm cData10362 cData4 :=
  (.star cData10370)

def cData10372 : TypedTerm cData10362 cData4 :=
  (.mul cData10368 cData10371)

def cData10373 : TypedTerm cData10362 cData4 :=
  (.snd cData10367)

def cData10374 : TypedTerm cData10362 cData4 :=
  (.snd cData10369)

def cData10375 : TypedTerm cData10362 cData4 :=
  (.star cData10374)

def cData10376 : TypedTerm cData10362 cData4 :=
  (.mul cData10373 cData10375)

def cData10377 : TypedTerm cData10362 cData4 :=
  (.add cData10372 cData10376)

def cData10378 : TypedTerm cData10362 cData4 :=
  (.add cData10366 cData10377)

def cData10379 : TypedTerm cData10362 cData4 :=
  (.mul cData10378 cData10378)

def cData10380 : TypedTerm cData10362 cData4 :=
  (.mul cData10379 cData10378)

def cData10381 : TypedTerm cData10362 cData4 :=
  (.neg cData10377)

def cData10382 : TypedTerm cData10362 cData4 :=
  (.add cData10366 cData10381)

def cData10383 : TypedTerm cData10362 cData4 :=
  (.mul cData10382 cData10382)

def cData10384 : TypedTerm cData10362 cData4 :=
  (.mul cData10383 cData10382)

def cData10385 : TypedTerm cData10362 cData4 :=
  (.inv cData10384)

def cData10386 : TypedTerm cData10362 cData4 :=
  (.ite cData10365 cData10380 cData10385)

def cData10387 : TypedTerm cData10362 cData4 :=
  (.mul cData10364 cData10386)

def cData10388 : TypedTerm cData10360 cData4 :=
  (.sum cData10361 cData10387)

def cData10389 : TypedTerm cData10353 cData6 :=
  (.lam cData10388)

def cData10390 : TypedFormula cData10353 :=
  (.eq cData10359 cData10389)

def cData10391 : TypedFormula cData10352 :=
  (.ex cData16 cData10390)

def cData10392 : TypedFormula cData9076 :=
  (.all cData8 cData10391)

def cData10393 : TypedTerm cData9076 cData4 :=
  (.fst cData10226)

def cData10394 : TypedTerm cData9076 cData4 :=
  (.mul cData10211 cData10393)

def cData10395 : TypedTerm cData9076 cData4 :=
  (.snd cData10226)

def cData10396 : TypedTerm cData9076 cData4 :=
  (.mul cData10214 cData10395)

def cData10397 : TypedTerm cData9076 cData4 :=
  (.add cData10394 cData10396)

def cData10398 : TypedFormula cData9076 :=
  (.eq cData10397 cData10217)

def cData10399 : TypedTerm cData9076 cData4 :=
  (.mul cData10210 cData10395)

def cData10400 : TypedTerm cData9076 cData4 :=
  (.mul cData10213 cData10393)

def cData10401 : TypedTerm cData9076 cData4 :=
  (.neg cData10400)

def cData10402 : TypedTerm cData9076 cData4 :=
  (.add cData10399 cData10401)

def cData10403 : TypedFormula cData9076 :=
  (.eq cData10402 cData10223)

def cData10404 : TypedFormula cData9076 :=
  (.conj cData10398 cData10403)

def cData10405 : TypedTerm cData10117 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData10406 : TypedTerm cData10117 cData11 :=
  (.snd cData10405)

def cData10407 : TypedTerm cData10117 cData10 :=
  (.snd cData10406)

def cData10408 : TypedTerm cData10117 cData5 :=
  (.fst cData10407)

def cData10409 : TypedTerm cData10117 cData4 :=
  (.fst cData10408)

def cData10410 : TypedTerm cData10117 cData4 :=
  (.star cData10409)

def cData10411 : TypedTerm cData10117 cData4 :=
  (.mul cData10410 cData10123)

def cData10412 : TypedTerm cData10117 cData4 :=
  (.snd cData10408)

def cData10413 : TypedTerm cData10117 cData4 :=
  (.star cData10412)

def cData10414 : TypedTerm cData10117 cData4 :=
  (.mul cData10413 cData10127)

def cData10415 : TypedTerm cData10117 cData4 :=
  (.add cData10411 cData10414)

def cData10416 : TypedTerm cData10117 cData4 :=
  .zero

def cData10417 : TypedFormula cData10117 :=
  (.eq cData10415 cData10416)

def cData10418 : TypedTerm cData10117 cData4 :=
  (.mul cData10409 cData10127)

def cData10419 : TypedTerm cData10117 cData4 :=
  (.mul cData10412 cData10123)

def cData10420 : TypedTerm cData10117 cData4 :=
  (.neg cData10419)

def cData10421 : TypedTerm cData10117 cData4 :=
  (.add cData10418 cData10420)

def cData10422 : TypedTerm cData10117 cData4 :=
  (.fst cData10406)

def cData10423 : TypedFormula cData10117 :=
  (.eq cData10421 cData10422)

def cData10424 : TypedFormula cData10117 :=
  (.conj cData10417 cData10423)

def cData10425 : TypedTerm cData10117 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10426 : TypedFormula cData10117 :=
  (.eq cData10122 cData10425)

def cData10427 : TypedFormula cData10117 :=
  (.imp cData10424 cData10426)

def cData10428 : TypedFormula cData9076 :=
  (.all cData5 cData10427)

def cData10429 : TypedFormula cData9076 :=
  (.conj cData10404 cData10428)

def cData10430 : TypedTerm cData10353 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData10431 : TypedTerm cData10353 cData11 :=
  (.snd cData10430)

def cData10432 : TypedTerm cData10353 cData10 :=
  (.snd cData10431)

def cData10433 : TypedTerm cData10353 cData9 :=
  (.snd cData10432)

def cData10434 : TypedTerm cData10353 cData6 :=
  (.app cData10433 cData10358)

def cData10435 : TypedTerm cData10362 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))

def cData10436 : TypedTerm cData10362 cData4 :=
  (.ite cData10435 cData10380 cData10385)

def cData10437 : TypedTerm cData10362 cData4 :=
  (.mul cData10364 cData10436)

def cData10438 : TypedTerm cData10360 cData4 :=
  (.sum cData10361 cData10437)

def cData10439 : TypedTerm cData10353 cData6 :=
  (.lam cData10438)

def cData10440 : TypedFormula cData10353 :=
  (.eq cData10434 cData10439)

def cData10441 : TypedFormula cData10352 :=
  (.ex cData16 cData10440)

def cData10442 : TypedFormula cData9076 :=
  (.all cData8 cData10441)

def cData10443 : TypedTerm cData9076 cData7 :=
  (.fst cData10206)

def cData10444 : TypedTerm cData10317 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData10445 : TypedTerm cData10317 cData4 :=
  (.ite cData10444 cData10333 cData10338)

def cData10446 : TypedTerm cData10117 cData6 :=
  (.lam cData10445)

def cData10447 : TypedTerm cData9076 cData7 :=
  (.lam cData10446)

def cData10448 : TypedFormula cData9076 :=
  (.eq cData10443 cData10447)

def cData10449 : TypedTerm cData9076 cData4 :=
  (.star cData10223)

def cData10450 : TypedTerm cData9076 cData4 :=
  (.mul cData10449 cData10223)

def cData10451 : TypedFormula cData9076 :=
  (.eq cData10450 cData9078)

def cData10452 : TypedTerm cData9076 cData4 :=
  (.mul cData10211 cData10210)

def cData10453 : TypedTerm cData9076 cData4 :=
  (.mul cData10214 cData10213)

def cData10454 : TypedTerm cData9076 cData4 :=
  (.add cData10452 cData10453)

def cData10455 : TypedFormula cData9076 :=
  (.eq cData10454 cData9078)

def cData10456 : TypedFormula cData9076 :=
  (.conj cData10451 cData10455)

def cData10457 : TypedFormula cData9076 :=
  (.conj cData10448 cData10456)

def cData10458 : TypedFormula cData9076 :=
  (.conj cData10442 cData10457)

def cData10459 : List (TypedFormula cData9076) :=
  [cData10296, cData10315, cData10351, cData10392, cData10429, cData10458]

def cData10460 : TypedTerm cData9076 cData4 :=
  (.star cData9088)

def cData10461 : TypedTerm cData9076 cData4 :=
  (.mul cData9080 cData10460)

def cData10462 : TypedTerm cData9076 cData4 :=
  (.star cData9093)

def cData10463 : TypedTerm cData9076 cData4 :=
  (.mul cData9098 cData10462)

def cData10464 : TypedTerm cData9076 cData4 :=
  (.add cData10461 cData10463)

def cData10465 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData10464)

def cData10466 : TypedTerm cData9076 cData4 :=
  (.mul cData10465 cData10465)

def cData10467 : TypedTerm cData9076 cData4 :=
  (.mul cData10466 cData10465)

def cData10468 : TypedTerm cData9076 cData4 :=
  (.mul cData9116 cData9124)

def cData10469 : TypedTerm cData9076 cData4 :=
  (.mul cData9121 cData9127)

def cData10470 : TypedTerm cData9076 cData4 :=
  (.add cData10468 cData10469)

def cData10471 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData10470)

def cData10472 : TypedTerm cData9076 cData4 :=
  (.mul cData10471 cData10471)

def cData10473 : TypedTerm cData9076 cData4 :=
  (.mul cData10472 cData10471)

def cData10474 : TypedFormula cData9076 :=
  (.eq cData10467 cData10473)

def cData10475 : TypedFormula cData9076 :=
  (.imp cData10474 cData9237)

def cProof59 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted59 : checkTyped inferRule cData9076 cData10459 cData10475 cProof59 = true :=
  by decide +kernel

def cProof60 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.mul (.mul (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.mul (.mul (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))

theorem cAccepted60 : checkTyped inferRule cData9076 cData10459 cData10474 cProof60 = true :=
  by decide +kernel

def cData10476 : Formula :=
  (.eq (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.mul (.mul (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))))

def cProof61 : P :=
  (.impElim cData10476 cProof59 cProof60)

theorem cAccepted61 : checkTyped inferRule cData9076 cData10459 cData9237 cProof61 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData9076 cData10459 cData9237 cData10474 cData10476 cProof59 cProof60 (by rfl) cAccepted59 cAccepted60)

def cProof62 : P :=
  (.allIntro cProof61)

theorem cAccepted62 : checkTyped inferRule cData9075 cData10260 cData9238 cProof62 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData9075 cData10260 (.prod .scalar .scalar) cData9237 cProof61 cAccepted61)

def cProof63 : P :=
  (.allIntro cProof62)

theorem cAccepted63 : checkTyped inferRule cData9074 cData10060 cData9239 cProof63 = true :=
  (NativeJointStructuralComposition.allIntro inferRule cData9074 cData10060 (.prod .scalar .scalar) cData9238 cProof62 cAccepted62)
end Concise.NativeJointCompositionalCertificate
