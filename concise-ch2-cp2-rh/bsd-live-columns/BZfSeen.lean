import BZfMoment
import BZfCopies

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

/-- Compare the actual union observation and the signed stride strictly
    after its prime, with both last weights restricted at that endpoint. -/
def BZfSeen (Q : X → X → Prop) (e o A B i r : X) (F G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∀ g, rc_count Q e o g → ¬ SameRow Q g o → ∀ b, rc_count Q e o b →
      ∃ n p, BZcMoment Q e o m r n G ∧ Within Q e o b n ∧ CountPrime Q e o p ∧
        ¬ CountDvd Q e o p g ∧ Smaller Q e o p n ∧
        (∀ z, BKAt Q e o G n p z → ¬ SameRow Q z o) ∧ BZfHit Q e o A B p i F G n

/-- On those same endpoints, the union accounts for every copy exactly
    when the two lists have no common position. -/
theorem bzf_seen (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BCuList Q e o A B j F) (second : BCuList Q e o A B l R)
    (sum : IntrinsicSum Q j l i) :
    BZfSeen Q e o A B i r (fun x y => F x y ∨ R x y) G ↔ ∀ x y, F x y → ¬ R x y := by
  obtain ⟨s,q,_,sq,_,_,apart,out⟩ := bzf_union w hA hB first second sum
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  constructor
  · intro seen
    obtain ⟨g,hg,ng,all⟩ := out
    obtain ⟨n,p,moment,_,hp,miss,_,live,hit⟩ :=
      seen e (count_one w) (am_one_live w) g hg ng o (rc_null am_refl)
    have same := (all p hp miss n G moment.1 moment.2.1 data live i).mp hit
    exact apart.mp ((an_group w).cancel sq
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2 same)
  intro disjoint m hm nm g hg ng b hb
  obtain ⟨t,ht,nt,both⟩ := bv_join w (bv_keep hg ng) out
  obtain ⟨n,p,moment,bn,hp,miss,pn,all⟩ :=
    bzf_moment w hA hB mask nh path hr nr hm nm ht nt hb
  have live := all G data (bk_unit w (bu_start am_refl am_refl) path)
  obtain ⟨pg,test⟩ := both p hp miss
  have same := am_rev ((rc_add_zero w (apart.mpr disjoint)).mp sq)
  exact ⟨n,p,moment,bn,hp,pg,pn,live,(test n G moment.1 moment.2.1 data live i).mpr same⟩

#print axioms BZfSeen
#print axioms bzf_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
