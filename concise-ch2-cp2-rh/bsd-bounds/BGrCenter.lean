import BGrHold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The two endpoints may have different distances from n. -/
theorem bgr_center (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hK : rc_count Q e o E) (linear : BGrLinear Q e o E G)
    (hm : rc_count Q e o m) (mk : am_mul Q e o m E a)
    (aa : IntrinsicSum Q a a A) (AA : IntrinsicSum Q A A B)
    (mm : IntrinsicSum Q m m i) (ii : IntrinsicSum Q i i j) (jj : IntrinsicSum Q j j l)
    (hn : rc_count Q e o n) (nt : IntrinsicSum Q n n t)
    (hd : rc_count Q e o d) (dd : am_mul Q e o d d r)
    (br : am_mul Q e o B r q) (qn : Within Q e o q n)
    (hb : rc_count Q e o b) (bt : Within Q e o b t)
    (hc : rc_count Q e o c) (ct : Within Q e o c t)
    (hv : rc_count Q e o v) (vd : Within Q e o v d) (bv : IntrinsicSum Q b v n)
    (hy : rc_count Q e o y) (yd : Within Q e o y d) (ny : IntrinsicSum Q n y c)
    (left : BGrTest Q e o G l b) (right : BGrTest Q e o G l c) :
    BGrTest Q e o G m n := by
  intro u x z read mu nn
  have ha := count_mul w hm hK mk
  have hA := count_add w ha ha aa
  have hB := count_add w hA hA AA
  obtain ⟨p,scan⟩ := bo_exists w data (rc_null am_refl) hn
  have atSign : ∀ k x, SameRow Q k m ∨ IntrinsicSum Q m k o →
      am_mul Q e o k u x → Within Q e o x z := by
    intro k x km ku
    obtain ⟨s,kp,_⟩ := am_total w (ad_axis w ku) p
    have sign : Box Q e o k m := ⟨m,hm,bo_inside w,km⟩
    have hs := whole_mul w (be_integer w sign) (bo_signed w data scan) kp
    rcases hs with hs|⟨s₁,hs₁,ss⟩
    · obtain ⟨Y,hY,yy⟩ := cd_mul w hy hy
      obtain ⟨Z,_,by'⟩ := cd_mul w hB hY
      exact bgr_hold w data hK linear hm km mk aa AA mm ii jj hn nn nt read ku scan kp
        hc ct hy yy by' (within_trans w (be_mono w hB (be_both w hy hd yd yy dd) by' br) qn)
        (.inl ⟨ny,s,hs,((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩) right
    obtain ⟨V,hV,vv⟩ := cd_mul w hv hv
    obtain ⟨W,_,bw⟩ := cd_mul w hB hV
    exact bgr_hold w data hK linear hm km mk aa AA mm ii jj hn nn nt read ku scan kp
      hb bt hv vv bw (within_trans w (be_mono w hB (be_both w hv hd vd vv dd) bw br) qn)
      (.inr ⟨bv,s₁,hs₁,an_swap w ss⟩) left
  obtain ⟨k,mk'⟩ := (an_group w).reversible.onto m o
  have neg : Box Q e o k m := ⟨m,hm,bo_inside w,.inr mk'⟩
  obtain ⟨x₁,ku,_⟩ := am_total w (bx_box_axis w neg) u
  exact bds_box w (whole_mul w (.inl hm) (bo_signed w (bo_sum_data w data) read) mu)
    (ad_right w (an_group w) mk' mu ku am_zero_left)
    (atSign m x (.inl am_refl) mu) (atSign k x₁ (.inr mk') ku)

#print axioms bgr_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
