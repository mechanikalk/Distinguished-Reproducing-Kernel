import BGbRange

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

/-- At the mark two, a positive actual count supplies a first direction. -/
theorem bgb_first (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (common : BCeTotal Q e o A B h n r l) (nl : ¬ SameRow Q l o) :
    BUIndependent Q e o A B e := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
  obtain ⟨x,y,gate,pt⟩ := (bce_live w hr ar br hp wide (common.2 p hp ph wide).1).mp nl
  exact bpo_one w two prime hA hB ⟨x,⟨y,pt⟩,gate.2⟩

/-- A positive interval at a single box recovers both conditions. -/
theorem bgb_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    (∃ r b, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧ rc_count Q e o b ∧
      BGbRange Q e o A B h n r i j m e b G) ↔
      BOFades Q e o (BUCoeff Q e o A B h) j ∧ BUIndependent Q e o A B e := by
  constructor
  · rintro ⟨r,b,hr,ar,br,hb,pass⟩
    obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
    obtain ⟨fade,el,_⟩ := (bgb_range w hr ar br mask nh prime common path ij eight hb).mp pass
    refine ⟨fade,bgb_first w hr ar br mask nh two prime common ?_⟩
    intro lo
    have le : Within Q e o l e := ⟨e,count_one w,
      (ag_rows w lo am_refl am_refl).mpr
        (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)⟩
    exact am_one_live w (am_trans (count_bound_antisymm w el le) lo)
  · rintro ⟨fade,ind⟩
    obtain ⟨r,hr,ar,br,large⟩ := bce_many w hA hB mask nh two prime ind (count_one w)
    obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
    exact ⟨r,l,hr,ar,br,common.1,(bgb_range w hr ar br mask nh prime common path ij eight common.1).mpr
      ⟨fade,large r l hr (bo_inside w) common,bo_inside w⟩⟩

/-- At all boxes the zero proposal detects exactly fading in the
    absence of a first independent direction. -/
theorem bgb_zero (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    (∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
      BGbTail Q e o A B h n r i j m o G) ↔
      BOFades Q e o (BUCoeff Q e o A B h) j ∧ ¬ BUIndependent Q e o A B e := by
  constructor
  · intro pass
    obtain ⟨r,hr,ar,br,_⟩ := bce_cover w hA hB (bcu_empty (s := o) am_refl)
    obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
    refine ⟨((bgb_tail w hr ar br mask nh prime common path ij eight (rc_null am_refl)).mp (pass r hr ar br)).1,?_⟩
    intro ind
    obtain ⟨s,p,k,hs,as',bs,hp,ph,wide,nk,fit⟩ :=
      (bce_first w hA hB mask nh two prime path).mp ind
    obtain ⟨u,univ⟩ := bce_common w hs as' bs mask nh prime
    have ou := ((bgb_tail w hs as' bs mask nh prime univ path ij eight
      (rc_null am_refl)).mp (pass s hs as' bs)).2
    exact nk (am_trans (((univ.2 p hp ph wide).2 i G path k).mp fit) (am_rev ou))
  · rintro ⟨fade,none⟩ r hr ar br
    obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
    refine (bgb_tail w hr ar br mask nh prime common path ij eight (rc_null am_refl)).mpr ⟨fade,?_⟩
    rcases rc_cases common.1 with lo|⟨a,ha,ae⟩
    · exact am_rev lo
    · exact (none (bgb_first w hr ar br mask nh two prime common (roc_live w ha ae))).elim

#print axioms bgb_first
#print axioms bgb_rank
#print axioms bgb_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
