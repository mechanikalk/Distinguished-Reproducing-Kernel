import BMcReturn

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

/-- At a nonunit spacing d both interpolation indices lie strictly
    below n. Thus estimates on earlier totals alone suffice, even when
    the spacing itself reaches n. -/
theorem bxd_strict (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m r i u ∨ ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (ne : ¬ SameRow Q d e)
    (hit : BKAt Q e o F n d v) (dm : am_mul Q e o d m j) (jv : am_mul Q e o j v x)
    (nn' : am_mul Q e o n n a) (ra : am_mul Q e o r a b) (cn : am_mul Q e o c n s)
    (ds : am_mul Q e o d s z) (bz : IntrinsicSum Q b z h) : Box Q e o x h := by
  have hj := count_mul w hd hm dm
  obtain ⟨l,hl,dj⟩ := cd_mul w hd hj
  have hb := count_mul w hr (count_mul w hn hn nn') ra
  have hz := count_mul w hd (count_mul w hc hn cn) ds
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
    have lt : Smaller Q e o i n := by
      refine (bsp_compare w hn (.inl hi)).resolve_left ?_
      intro back
      have de := be_order w hi ni hd (count_one w) (aq_comm w di (cd_axis w hi))
        (am_one_right w (cd_axis w hi)) (within_trans w pn back)
      exact ne (count_bound_antisymm w de (be_pos w hd nd))
    rcases test i u hi ni lt obs with ok|early
    · exact be_extent w ⟨z,hz,bz⟩
        (be_read w (be_stretch w hd hi hn hr dm dj di pn ok) lu nn' ra)
    obtain ⟨y,mu,_⟩ := am_total w (cd_axis w hm) u
    obtain ⟨v',ju,_⟩ := am_total w (cd_axis w hj) u
    obtain ⟨q,hq,c_d⟩ := cd_mul w hc hd
    obtain ⟨_,_,dq⟩ := cd_mul w hd hq
    have dy := bhc_assoc w dm mu ju
    have dv := bhc_assoc w dj ju lu
    have step := bq_box_mul w (be_self w hd) (early y mu) dy (aq_comm w c_d (cd_axis w hd))
    have dz := be_mono w hd (be_mono w hc dn c_d cn) dq ds
    exact be_extent w (within_trans w dz ⟨b,hb,an_swap w bz⟩)
      (bq_box_mul w (be_self w hd) step dv dq)
  obtain ⟨i,q,r',s',t,A,B,a',b',_,hi,iq,⟨hq,hr',_,p,dq,pr⟩,re,hs',st,old,cur,
    _,_,_,sa,tb,ab⟩ := bk_interpolate w data hd nd hn hit
  have pn : Within Q e o p n := ⟨r',hr',pr⟩
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  obtain ⟨k,_,di⟩ := cd_mul w hd hi
  have kn := within_trans w (be_mono w hd le di dq) pn
  have out := bo_sum_data w (bo_sum_data w (bk_stride w data hd nd))
  have box := be_mix w hd nd hj hh (count_one w) (out.2.1 n v hn nn hit) dj hs' (rc_succ hr' re) st
    (endpoint i A k hi di kn old) (endpoint q B p hq dq pn cur) sa tb ab
  exact be_read w box jv am_one_left h1

#print axioms bxd_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
