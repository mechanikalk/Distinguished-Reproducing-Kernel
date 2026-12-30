import BGbBase
import BGbTriangle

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

/-- Clear a signed numerator against the unit total at the same endpoint. -/
theorem bgb_measure (w : rw_marked Q e o f M D P)
    (data : BOData Q e o V) (ha : Whole Q e o a) (hb : rc_count Q e o b)
    (rate : BGeRate Q e o a b V) :
    ∃ R, BOData Q e o R ∧ BOThin Q e o R ∧
      ∀ n x y z u v, BOTotal Q e o V n x → BOTotal Q e o (BAOnes Q e) n y →
        BOTotal Q e o R n z → am_mul Q e o b x u → am_mul Q e o a y v →
        IntrinsicSum Q z v u := by
  have ra := am_star_axis w (whole_real w ha)
  obtain ⟨R,src,thin,residual⟩ := rate
  obtain ⟨F,left,scale⟩ := bge_mul w data (show Whole Q e o b from .inl hb)
  obtain ⟨G,right,mult⟩ := bge_mul w (ba_ones w) ha
  have add : BGeAdd Q e o R G F := by
    intro n z v u hn nn nz nv nu
    obtain ⟨x,nx⟩ := data.1 n hn nn
    have av := am_congr w (am_one_right w ra)
      (mult n e v hn nn am_refl nv) am_refl am_refl
    exact (ag_rows w am_refl av am_refl).mp
      (residual n x z u hn nn nx nz (scale n x u hn nn nx nu))
  refine ⟨R,src,thin,?_⟩
  intro n x y z u v tx ty tz bx ay
  have hn := tx (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ ij _ => rc_succ hi ij)
  obtain ⟨r,tr⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨s,ts⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have ru := am_congr w (bsl_total w left (cd_axis w hb) scale tx tr) bx am_refl am_refl
  have sv := am_congr w (bsl_total w right ra mult ty ts) ay am_refl am_refl
  exact (ag_rows w am_refl sv ru).mp ((bfs_totals w src right left add).1 n z s r tz ts tr)

/-- At twice the requested precision, the square bound for the
    residual implies the triangle bound for the original totals. -/
theorem bgb_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hm : rc_count Q e o m)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (hn : ¬ SameRow Q m o)
    (neg : IntrinsicSum Q v c o) (rate : BGeRate Q e o c u F) :
    BGbCheck Q e o m v u F := by
  have hc := whole_neg w (.inl hv) neg
  obtain ⟨R,src,thin,measure⟩ := bgb_measure w data hc hu rate
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨k,hk,dm⟩ := cd_mul w hd hm
  obtain ⟨b,hb,small⟩ := thin k hk (aq_live w dm nd hn)
  refine ⟨b,hb,?_⟩
  intro n x t a z r s hN nn bn tx tri ux vt az mr
  obtain ⟨y,ty⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hN
  obtain ⟨j,ct,_⟩ := am_total w (am_star_axis w (whole_real w hc)) t
  have yj := measure n x t y a j tx tri ty ux ct
  have jz := ad_right w (an_group w) (an_swap w neg) ct vt am_zero_left
  have yr := (rc_add_zero w am_refl).mp (az_rotate w yj jz az)
  have my := am_move w mr am_refl (am_rev yr) am_refl
  obtain ⟨q,_,sq⟩ := cd_mul w hN hN
  obtain ⟨l,dt,_⟩ := am_total w (cd_axis w hd) t
  obtain ⟨p,ds,_⟩ := am_total w (cd_axis w hd) s
  obtain ⟨ht,_,_,ql⟩ := bgb_triangle w hN nn sq tri ((ri_double w two).mp dt)
  have hs := whole_mul w (.inl hm) (bo_signed w (bo_sum_data w src) ty) my
  exact be_drop w hd nd ht hs ds dt (be_extent w ql
    (small n y p q hN nn bn ty (am_compose w dm my ds) sq))

#print axioms bgb_measure
#print axioms bgb_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
