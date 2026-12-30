import BXdStep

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
variable {E₀ : X → Prop}

/-- Descent on the endpoint closes a first bound everywhere. Since all
    earlier endpoints are available, the exception price is zero. -/
theorem bxd_start (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (some : BXdSome Q e o F) (two : IntrinsicSum Q e e a) (four : IntrinsicSum Q a a b) :
    ∃ d q g s, rc_count Q e o d ∧ IntrinsicSum Q b d q ∧ IntrinsicSum Q q e g ∧
      IntrinsicSum Q g e s ∧ BEAfter Q e o (BODiv Q e o F) k s := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ha := rc_succ (count_one w) two
  have hb := count_add w ha ha four
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨p,hp,late⟩ := some k hk nk
  obtain ⟨d,hd,early⟩ := be_prefix w (bo_repeat_data w data) hk hp
  obtain ⟨q,bd⟩ := plus b d
  obtain ⟨g,qg⟩ := plus q e
  obtain ⟨s,gs⟩ := plus g e
  obtain ⟨r,sr⟩ := plus s e
  obtain ⟨i,re⟩ := plus r e
  obtain ⟨j,qq⟩ := plus q q
  have hq := count_add w hb hd bd
  have hs := rc_succ (rc_succ hq qg) gs
  have hr := rc_succ hs sr
  have room := bxd_space w two four ⟨d,hd,bd⟩ qg gs sr re qq
  refine ⟨d,q,g,s,hd,bd,qg,gs,o,ho,?_⟩
  intro n x hn _ _ orig
  refine row_count_descent w (fun n => ∀ u, BOTotal Q e o (BODiv Q e o F) n u →
    BEBox Q e o k s n u) ?_ hn x orig
  intro n hn ih u obs
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w hk hs no obs
  obtain ⟨y,hy,np|pn⟩ := rc_distance w hn hp
  · exact be_more w hn (within_trans w ⟨b,hb,an_swap w bd⟩ ⟨a,ha,az_rotate w qg two gs⟩)
      (early n u hn nn ⟨y,hy,np⟩ obs)
  refine bxd_step w data hk hn hq qg gs sr re qq room obs (late n hn nn ⟨y,hy,pn⟩) ?_
  intro t m x l v z ht nt base mk hl ratio hit sub
  refine bxd_change w data hn nn ht nt base hk hr ho (count_one w) hl ?_ ?_ ?_ mk obs hit sub
  · exact fun i u hi _ lt total =>
      .inl (be_more w hi ⟨e,count_one w,sr⟩ (ih i hi lt u total))
  · intro _ _ x y z q os mx te qn
    have xo := (am_zero w os).mpr (.inl am_refl)
    have yo := (am_zero w mx).mpr (.inr xo)
    have qt := am_congr w te (am_one_right w (cd_axis w ht)) am_refl am_refl
    exact ⟨z,count_mul w (count_move w ht (am_rev qt)) hn qn,
      an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  intro a y b c d tr te mr ay bl
  have yt := am_congr w te (am_one_right w (cd_axis w ht)) am_refl am_refl
  exact ratio a b c d tr mr ((ag_rows w am_refl yt am_refl).mp ay) bl

#print axioms bxd_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
