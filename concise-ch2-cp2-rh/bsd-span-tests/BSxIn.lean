import BSxKeep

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

/-- Conversely, one wide observation controls the actual total
    at the same ordinate. There is no eventual size premise. -/
theorem bsx_in (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (two : IntrinsicSum Q e e j) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (jm : am_mul Q e o j m k) (jj : am_mul Q e o j j l)
    (lk : am_mul Q e o l k i) (ij : am_mul Q e o i j E) :
    ∃ b, rc_count Q e o b ∧ ∀ c u y s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BOTotal Q e o H c u → am_mul Q e o m u y → am_mul Q e o c c s →
      ∀ F p a n d r v x g z, BPtGap Q e o A B h F H c p a n d →
        am_mul Q e o j d r → Within Q e o p r → BKAt Q e o H n p v →
        am_mul Q e o d v x → am_mul Q e o E x g → am_mul Q e o n n z → Box Q e o g z →
        Box Q e o y s := by
  have hj := rc_succ (count_one w) two
  have hk := count_mul w hj hm jm
  have hi := count_mul w (count_mul w hj hj jj) hk lk
  obtain ⟨b,hb,err⟩ := bor_error w data small hk (aq_live w jm (ri_two_live w two) nm)
  refine ⟨b,hb,?_⟩
  intro c u y s hc nc bc total mu cc F p a n d r v x g z gap jd pr obs dv ex nn box
  obtain ⟨hd,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨hp,_,hn,div,_⟩ := left
  obtain ⟨x',pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨g',ix,_⟩ := am_total w (cd_axis w hi) x'
  obtain ⟨v',iv,_⟩ := am_total w (cd_axis w hi) v
  obtain ⟨q,jx,_⟩ := am_total w (cd_axis w hj) x
  have rv := am_compose w jd dv jx
  have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
  have hr := count_mul w hj hd jd
  have nr : ¬ SameRow Q r o := by
    intro ro
    obtain ⟨g₁,hg,pg⟩ := pr
    exact hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ro).mp pg)).1
  have scaled := bpt_scale w hp.1 hr nr pr (whole_mul w (.inl hi) hv iv)
    (count_mul w hn hn nn) (packet_commute w iv pv ix)
    (packet_commute w iv rv (bhc_assoc w ij jx ex)) box
  have hs := count_mul w hc hc cc
  obtain ⟨R',_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨V',kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨X',kx,_⟩ := am_total w (cd_axis w hk) x'
  have bound := (bor_scale w two jj hk lk hp.1 hp.2.1 hn nc div hv pv kv kx ix cc ps nn).2 scaled
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp.1) u
  obtain ⟨u',ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨t',kt,_⟩ := am_total w (cd_axis w hk) t
  obtain ⟨_,_,vy,ky,rest⟩ := err c p a n v u t s R' hc nc bc hp.1 hp.2.1 hn div obs total pu cc ps
  have hu := bo_signed w (bo_sum_data w data) total
  refine bb_middle_half w two hm jm hu hs mu ku ?_
  intro q' ss
  have hq := count_add w hs hs ss
  obtain ⟨_,_,pq⟩ := cd_mul w hp.1 hq
  exact be_drop w hp.1 hp.2.1 hq (whole_mul w (.inl hk) hu ku)
    (packet_commute w ku pu kt) pq
    (be_plus w bound rest (ag_distrib w vy kv ky kt) (ag_distrib w ss ps ps pq))

#print axioms bsx_in
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
