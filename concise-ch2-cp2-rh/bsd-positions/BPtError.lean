import BPtGap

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

/-- The same signed reading at the lower deletion and the ordinary
    total at its ordinate. Neither the choice of the earlier marks
    nor a bound on the total enters the cutoff. -/
theorem bpt_error (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ A B h F G c p a n d v u x y z s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BPtGap Q e o A B h F G c p a n d →
      BKAt Q e o H n p v → BOTotal Q e o H c u →
      am_mul Q e o d v x → am_mul Q e o p u y → am_mul Q e o d y z →
      am_mul Q e o n n s →
      ∃ r t, IntrinsicSum Q x r z ∧ am_mul Q e o k r t ∧ Box Q e o t s := by
  obtain ⟨b,hb,late⟩ := bor_error w data small hk nk
  refine ⟨b,hb,?_⟩
  intro A B h F G c p a n d v u x y z s hc nc bc gap obs total dx pu dy nn
  obtain ⟨l,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  have dp : Within Q e o d p := ⟨l,count_add w hc hc cc,an_swap w (bpt_exact w gap cc)⟩
  obtain ⟨hd,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨hp,_,hn,div,_⟩ := left
  obtain ⟨m,hm,sq⟩ := cd_mul w hc hc
  obtain ⟨j,hj,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨r,g,vr,kr,bound⟩ := late c p a n v u y m j hc nc bc hp.1 hp.2.1 hn div obs total pu sq pm
  obtain ⟨t,dr,_⟩ := am_total w (cd_axis w hd) r
  obtain ⟨q,kt,_⟩ := am_total w (cd_axis w hk) t
  obtain ⟨i,_,dj⟩ := cd_mul w hd hj
  obtain ⟨f',_,pj⟩ := cd_mul w hp.1 hj
  have ij := be_mono w hj dp (aq_comm w dj (cd_axis w hj)) (aq_comm w pj (cd_axis w hj))
  obtain ⟨_,ha,_,g',pc,ga⟩ := div
  have gs := be_both w (count_mul w hp.1 hc pc) hn ⟨a,ha,ga⟩
    (am_compose w pc (packet_commute w pc sq pm) pj) nn
  exact ⟨t,q,ag_distrib w vr dx dr dy,kt,
    be_extent w (within_trans w ij gs)
      (bq_box_mul w (be_self w hd) bound (packet_commute w kr dr kt) dj)⟩

/-- With sufficiently many rows above c the gap can replace
    the full prime, even in an additive estimate. -/
theorem bpt_remainder (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ A B h F G c p a n d v x y s z l,
      Within Q e o b c → BPtGap Q e o A B h F G c p a n d →
      IntrinsicSum Q c c z → am_mul Q e o z c l → Within Q e o l p →
      BKAt Q e o H n p v → am_mul Q e o d v x → am_mul Q e o p v y →
      am_mul Q e o n n s →
      ∃ r t, IntrinsicSum Q x r y ∧ am_mul Q e o k r t ∧ Box Q e o t s := by
  obtain ⟨b,hb,late⟩ := bam_gain w data small k hk nk
  refine ⟨b,hb,?_⟩
  intro A B h F G c p a n d v x y s z l bc gap cc zc lp obs dv pv nn
  have dz := an_swap w (bpt_exact w gap cc)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨hp,_,hn,div,_⟩ := left
  have hz := count_add w div.1 div.1 cc
  obtain ⟨r,zv,_⟩ := am_total w (cd_axis w hz) v
  obtain ⟨u,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨t,kr,_⟩ := am_total w (cd_axis w hk) r
  exact ⟨r,t,ad_right w (an_group w) dz dv zv pv,kr,
    late p n c a v z l u t s hp.1 hp.2.1 bc hn div obs hz zc lp kv
      (packet_commute w kv zv kr) nn⟩

#print axioms bpt_error
#print axioms bpt_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
