import BGrLow
import BGrChord
import BGrEndpoint
import BGrBudget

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

/-- One test of the original total at one input. -/
def BGrTest (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (l b : X) : Prop :=
  ∀ v y r, BOTotal Q e o G b v → am_mul Q e o l v y →
    am_mul Q e o b b r → Box Q e o y r

/-- For the chosen sign take the side indicated by the first running
    total at n. A successful test anywhere on that side within the
    stated width bounds the signed second running total at n. -/
theorem bgr_hold (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hK : rc_count Q e o E) (linear : BGrLinear Q e o E G)
    (hm : rc_count Q e o m) (km : SameRow Q k m ∨ IntrinsicSum Q m k o)
    (mk : am_mul Q e o m E a) (aa : IntrinsicSum Q a a A) (AA : IntrinsicSum Q A A B)
    (mm : IntrinsicSum Q m m i) (ii : IntrinsicSum Q i i j) (jj : IntrinsicSum Q j j l)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n z) (nt : IntrinsicSum Q n n t)
    (read : BOTotal Q e o G n u) (ku : am_mul Q e o k u x)
    (scan : BOScan Q e o G o n p) (kp : am_mul Q e o k p s)
    (hb : rc_count Q e o b) (bt : Within Q e o b t)
    (hd : rc_count Q e o d) (dd : am_mul Q e o d d r) (br : am_mul Q e o B r q)
    (qn : Within Q e o q n)
    (dir : (IntrinsicSum Q n d b ∧ Within Q e o o s) ∨
      (IntrinsicSum Q b d n ∧ Within Q e o s o))
    (test : BGrTest Q e o G l b) : Within Q e o x z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ha := count_mul w hm hK mk
  have rk := ad_axis w ku
  have hi := count_add w hm hm mm
  have hj := count_add w hi hi ii
  have hl := count_add w hj hj jj
  obtain ⟨c,hc,at'⟩ := cd_mul w ha (count_add w hn hn nt)
  obtain ⟨g,hg,cd⟩ := cd_mul w hc hd
  obtain ⟨h,_,gd⟩ := cd_mul w hg hd
  obtain ⟨h₁,hh⟩ := plus h h
  obtain ⟨u₁,_,ar⟩ := cd_mul w ha (count_mul w hd hd dd)
  obtain ⟨v₁,_,Ar⟩ := cd_mul w (count_add w ha ha aa) (count_mul w hd hd dd)
  have cost := bgr_budget w hn ha hd dd ar (ad_right w grp aa ar ar Ar)
    (ad_right w grp AA Ar Ar br) qn nn nt at' cd gd hh
  obtain ⟨v,old⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hb
  obtain ⟨r₁,_,bb⟩ := cd_mul w hb hb
  obtain ⟨y,kv,_⟩ := am_total w rk v
  obtain ⟨y₁,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨y₂,yy⟩ := plus y y
  have small := bgr_endpoint w hm mm ii jj hn nt hb bt bb nn
    (bo_signed w (bo_sum_data w data) old) lv (test v y₁ r₁ old lv bb) km kv yy
  obtain ⟨z₁,yh⟩ := plus y h
  have sign : Box Q e o k m := ⟨m,hm,bo_inside w,km⟩
  refine bgr_half w (whole_mul w (be_integer w sign)
    (bo_signed w (bo_sum_data w data) read) ku) (count_mul w hn hn nn) ?_ yh yy hh small cost
  rcases dir with ⟨nd,os⟩|⟨bd,so⟩
  · exact (bgr_chord w data rk hn hd nd hc cd gd
      (bgr_low w hK linear hm km mk at' hn bt) read old ku kv).1 p s scan kp os z₁ yh
  exact (bgr_chord w data rk hb hd bd hc cd gd
    (bgr_low w hK linear hm km mk at' hb ⟨n,hn,nt⟩) old read kv ku).2 p s scan kp so z₁ yh

#print axioms BGrTest
#print axioms bgr_hold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
