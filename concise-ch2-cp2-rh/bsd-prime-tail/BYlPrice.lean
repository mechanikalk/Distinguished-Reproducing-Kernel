import BCrReturn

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Prime spacing puts every positive input of the interpolation strictly
    before n. A multiplier r at most d costs r c n on the bounded inputs. -/
theorem byl_price (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hc : rc_count Q e o c) (hk : rc_count Q e o k)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m k i u ∨ ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (hd : CountPrime Q e o d) (dn : Within Q e o d n) (hr : rc_count Q e o r) (rd : Within Q e o r d)
    (hit : BKAt Q e o F n d v) (rm : am_mul Q e o r m j) (jv : am_mul Q e o j v x)
    (nn' : am_mul Q e o n n a) (ka : am_mul Q e o k a b) (cn : am_mul Q e o c n s)
    (rs : am_mul Q e o r s z) (bz : IntrinsicSum Q b z h) : Box Q e o x h := by
  have nd := hd.2.1
  have hj := count_mul w hr hm rm
  obtain ⟨l,hl,dj⟩ := cd_mul w hd.1 hj
  have hb := count_mul w hk (count_mul w hn hn nn') ka
  have hz := count_mul w hr (count_mul w hc hn cn) rs
  have hh := count_add w hb hz bz
  have h1 := am_one_right w (cd_axis w hh)
  have endpoint : ∀ i u p, rc_count Q e o i → am_mul Q e o d i p → Within Q e o p n →
      BOTotal Q e o F i u → BEBox Q e o l h e u := by
    intro i u p hi di pn obs
    obtain ⟨U,lu,_⟩ := am_total w (cd_axis w hl) u
    refine ⟨U,e,h,lu,am_one_left,h1,?_⟩
    rcases hs_row_cases w i o with io|ni
    · exact ⟨o,rc_null am_refl,⟨h,hh,((an_group w).reversible.toProbeSum.zero (ra_origin w) h).1⟩,
        .inl ((am_zero w lu).mpr (.inr (bk_empty w io obs)))⟩
    have ip := cd_drop w hi hd.1 (aq_live w di nd ni) (aq_comm w di (cd_axis w hi)) hd.2.2.1
    rcases test i u hi ni (bh_up w ip pn) obs with ok|early
    · obtain ⟨α,hα,dm⟩ := cd_mul w hd.1 hm
      obtain ⟨β,hβ,dα⟩ := cd_mul w hd.1 hα
      obtain ⟨Y,αu,_⟩ := am_total w (cd_axis w hα) u
      obtain ⟨Z,βu,_⟩ := am_total w (cd_axis w hβ) u
      obtain ⟨T,dU,_⟩ := am_total w (cd_axis w hd.1) U
      obtain ⟨_,_,db⟩ := cd_mul w hd.1 hb
      have stretch := be_read w (be_stretch w hd.1 hi hn hk dm dα di pn ok) βu nn' ka
      have rY := bhc_assoc w (packet_commute w dm rm dj) αu lu
      have dY := bhc_assoc w dα αu βu
      have rZ := packet_commute w dY rY dU
      have hu := (bo_sum_data w (bo_sum_data w data)).2.1 i u hi ni obs
      exact be_extent w ⟨z,hz,bz⟩ (be_drop w hd.1 nd hb (whole_mul w (.inl hl) hu lu) dU db
        (bq_box_mul w (be_extent w rd (be_self w hr)) stretch rZ db))
    obtain ⟨y,mu,_⟩ := am_total w (cd_axis w hm) u
    obtain ⟨v',ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨q,hq,rc⟩ := cd_mul w hr hc
    obtain ⟨_,_,dc⟩ := cd_mul w hd.1 hc
    obtain ⟨_,_,dq⟩ := cd_mul w hd.1 hq
    have step := bq_box_mul w (be_self w hr) (early y mu) (bhc_assoc w rm mu ju) rc
    have dz := be_mono w hr (be_mono w hc dn (aq_comm w dc (cd_axis w hc)) cn)
      (packet_commute w dc rc dq) rs
    exact be_extent w (within_trans w dz ⟨b,hb,an_swap w bz⟩)
      (bq_box_mul w (be_self w hd.1) step (bhc_assoc w dj ju lu) dq)
  obtain ⟨i,q,r',s',t,A,B,a',b',_,hi,iq,⟨hq,hr',_,p,dq,pr⟩,re,hs',st,old,cur,
    _,_,_,sa,tb,ab⟩ := bk_interpolate w data hd.1 nd hn hit
  have pn : Within Q e o p n := ⟨r',hr',pr⟩
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  obtain ⟨k',_,di⟩ := cd_mul w hd.1 hi
  have kn := within_trans w (be_mono w hd.1 le di dq) pn
  have out := bo_sum_data w (bo_sum_data w (bk_stride w data hd.1 nd))
  have box := be_mix w hd.1 nd hj hh (count_one w) (out.2.1 n v hn nn hit) dj hs' (rc_succ hr' re) st
    (endpoint i A k' hi di kn old) (endpoint q B p hq dq pn cur) sa tb ab
  exact be_read w box jv am_one_left h1

#print axioms byl_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
