import BCeCommon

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

/-- A single free direction makes the common counts unbounded.
    All k witnesses may come from that one span. -/
theorem bce_many (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k) :
    ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      ∀ s l, rc_count Q e o s → Within Q e o r s →
        BCeTotal Q e o A B h n s l → Within Q e o k l := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨d,_,hn⟩ := cd_mul w hh prime.1
  obtain ⟨a,da⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨x,hit⟩ := (bpo_first w two prime hA hB mask nh hn da).1.mp ind
  have free := bpo_free w two prime hA hB (.inl prime.1)
    ⟨e,.inl (count_one w),am_one_right w (cd_axis w prime.1)⟩ hit
  have reach : BInReach Q e o A B n n :=
    ⟨fun _ h => h,fun _ _ => bpo_span w two prime hA hB mask nh⟩
  obtain ⟨F,points,_,_,_,_,all⟩ := bsg_many w reach
    (bu_closed w (bu_begin (s:=o) am_refl)).2 hk hit.1 free
  obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB points
  obtain ⟨p,hp,_,wide⟩ := bce_prime w hh nh hr
  have left := bce_full w hr ar br hp wide points inside
  refine ⟨r,hr,ar,br,?_⟩
  intro s l hs rs common
  obtain ⟨q,hq,qh,room⟩ := bce_prime w hh nh hs
  refine bce_transfer w hr ar br hp wide hs hq room inside ?_ left (common.2 q hq qh room).1
  intro u v mark
  have pair := bce_extend w rs (inside u v mark)
  exact ⟨pair,pair,(all u v mark).2.1⟩

/-- A positive deficit for the fixed bounded denominator test. No
    proposed point, list, span, or independence test is an input. -/
def BCePositive (Q : X → X → Prop) (e o A B h n i : X) (G : X → X → Prop) : Prop :=
  ∃ r p l, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧ CountPrime Q e o p ∧
    ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧ ¬ SameRow Q l o ∧
    BCeFit Q e o A B p i l (BCeGate Q e o n r) (BOTotal Q e o G)

theorem bce_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B e ↔ BCePositive Q e o A B h n i G := by
  constructor
  · intro ind
    obtain ⟨r,hr,ar,br,large⟩ := bce_many w hA hB mask nh two prime ind (count_one w)
    obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
    obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
    refine ⟨r,p,l,hr,ar,br,hp,ph,wide,?_,((common.2 p hp ph wide).2 i G path l).mpr am_refl⟩
    intro lo
    have le : Within Q e o l e := ⟨e,count_one w,
      (ag_rows w lo am_refl am_refl).mpr
        (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)⟩
    exact am_one_live w (am_trans (count_bound_antisymm w (large r l hr (bo_inside w) common) le) lo)
  rintro ⟨r,p,k,hr,ar,br,hp,ph,wide,nk,fit⟩
  obtain ⟨l,common⟩ := bce_common w hr ar br mask nh prime
  obtain ⟨tally,read⟩ := common.2 p hp ph wide
  have nl : ¬ SameRow Q l o := fun lo => nk (am_trans ((read i G path k).mp fit) lo)
  obtain ⟨x,y,gate,pt⟩ := (bce_live w hr ar br hp wide tally).mp nl
  exact bpo_one w two prime hA hB ⟨x,⟨y,pt⟩,gate.2⟩

#print axioms bce_many
#print axioms BCePositive
#print axioms bce_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
