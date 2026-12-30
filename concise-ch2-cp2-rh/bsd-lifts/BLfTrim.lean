import BLfTest
import BLfCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Test every layer on the same retained cells inside the old family
    using only the cofactors strictly between the two end blocks. -/
theorem blf_trim (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o)
    (test : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ c l t s x y z, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l →
      C x →
      BSimRange Q e o A B h F G c l t s x y z →
      ∀ p a n m, CountPrime Q e o p → BVAt Q e o p z c →
        IntrinsicSum Q n e m → BVCell Q e o p x z m →
        BOrLoss Q e o A B h F G c p a n →
        ∀ r d u V W N, BWnRoot Q e o c r → rc_count Q e o d → IntrinsicSum Q d r c →
          BLfMiddle Q e o H p a r d u → am_mul Q e o p u V →
          am_mul Q e o k V W → am_mul Q e o n n N → Box Q e o W N := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 test).2
  have cuts := blf_cut w data (bwn_shift w hA hB mask nh test)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨f,two⟩ := plus e e
  apply (blf_test w hA hB mask nh path pick ni test).trans
  constructor
  · intro all k hk nk
    obtain ⟨g,hg,fk⟩ := cd_mul w (rc_succ (count_one w) two) hk
    have ng := aq_live w fk (ri_two_live w two) nk
    obtain ⟨a,ha,full⟩ := all g hg ng
    obtain ⟨b,hb,cut⟩ := cuts g hg ng
    obtain ⟨u,hu,both⟩ := bb_middle_after w ha hb
    refine ⟨u,hu,?_⟩
    intro c l t s x y z hc nc uc cl cx range p a n m hp read nm cell loss r d j V W N
      root hd dr mid pj kV nn
    obtain ⟨ac,bc,_⟩ := both c uc
    have hn := loss.2.2.1
    obtain ⟨v,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
    obtain ⟨X,pv,_⟩ := am_total w (cd_axis w hp.1) v
    obtain ⟨Z,gX,_⟩ := am_total w (cd_axis w hg) X
    have bound := full c l t s x y z hc nc ac cl cx range p a n m v hp read nm cell loss obs X Z N pv gX nn
    obtain ⟨i,Y,D,T,part,pi,hY,YD,gD,small⟩ :=
      cut p n c a v r d X N hp.1 hp.2.1 hn loss.2.2.2.1 nc bc obs root hd dr pv nn
    have eq := am_congr w pi pj am_refl (blf_same w data part mid)
    obtain ⟨K,gY,_⟩ := am_total w (cd_axis w hg) Y
    refine bb_middle_half w two hk fk hY (count_mul w hn hn nn)
      (am_move w kV am_refl (am_rev eq) am_refl) gY ?_
    exact fun _ NN => bq_box_diff w bound small (ag_distrib w YD gY gD gX) NN
  intro all k hk nk
  obtain ⟨g,hg,fk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have ng := aq_live w fk (ri_two_live w two) nk
  obtain ⟨a,ha,middle⟩ := all g hg ng
  obtain ⟨b,hb,cut⟩ := cuts g hg ng
  obtain ⟨u,hu,both⟩ := bb_middle_after w ha hb
  refine ⟨u,hu,?_⟩
  intro c l t s x y z hc nc uc cl cx range p a n m v hp read nm cell loss obs X W N pv kX nn
  obtain ⟨ac,bc,_⟩ := both c uc
  have hn := loss.2.2.1
  obtain ⟨r,root⟩ := bwn_root w hc
  obtain ⟨d,hd,rd⟩ := bwn_root_le w hc root
  obtain ⟨i,Y,D,T,part,pi,_,YD,gD,small⟩ :=
    cut p n c a v r d X N hp.1 hp.2.1 hn loss.2.2.2.1 nc bc obs root hd (an_swap w rd) pv nn
  obtain ⟨K,gY,_⟩ := am_total w (cd_axis w hg) Y
  have bound := middle c l t s x y z hc nc ac cl cx range p a n m hp read nm cell loss
    r d i Y K N root hd (an_swap w rd) part pi gY nn
  obtain ⟨Z,gX,_⟩ := am_total w (cd_axis w hg) X
  have hX := whole_mul w (.inl hp.1) ((bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs) pv
  refine bb_middle_half w two hk fk hX (count_mul w hn hn nn) kX gX ?_
  exact fun _ NN => be_plus w bound small (ag_distrib w YD gY gD gX) NN

#print axioms blf_trim
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
