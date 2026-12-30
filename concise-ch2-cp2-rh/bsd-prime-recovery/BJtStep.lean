import BJtBound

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

/-- A single estimate for both possible spacings. -/
theorem bjt_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (dst : BOData Q e o R)
    (hp : CountPrime Q e o p) (hb : Whole Q e o b) (law : BJtLaw Q e o p b F G)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hc : Whole Q e o c) (unit : Box Q e o c e)
    (shift : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BKStride Q e o G q n x → R n y → am_mul Q e o c x y)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (hr : rc_count Q e o r) (br : Box Q e o b r) (rl : IntrinsicSum Q r e l)
    (sx : am_mul Q e o s l x) (dy : am_mul Q e o d q y) (le : Within Q e o x y)
    (hk : rc_count Q e o k) (ha : rc_count Q e o a)
    (sk : am_mul Q e o s k j) (da : am_mul Q e o d a g)
    (path : BORepeat Q e o F i H) (more : BORepeat Q e o R i W)
    (earlier : ∀ m u t, rc_count Q e o m → am_mul Q e o q m t → Within Q e o t n →
      BOTotal Q e o H m u → BEBox Q e o k a m u)
    (hn : rc_count Q e o n) (read : BOTotal Q e o W n z) : BEBox Q e o j g n z := by
  have hs := rc_succ hd ds
  have hg := count_mul w hd ha da
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w (count_mul w hs hk sk) hg no read
  obtain ⟨I,walk,rel⟩ := bjt_walk w data out hp hb law path
  obtain ⟨V,vdata,lift,copy⟩ := bjt_lift w out dst hq nq hc shift walk
  have mid := (bo_layer w out walk).2
  obtain ⟨z',read'⟩ := (bo_sum_data w (bo_sum_data w vdata)).1 n hn nn
  have same := bic_same w dst dst (fun m _ _ hm nm => dst.2.2 m m _ _ hm nm am_refl)
    lift more read' read
  obtain ⟨u,atq⟩ := (bk_at_data w mid hn).1 q hq nq
  have cz := am_move w (bsl_total w vdata (am_star_axis w (whole_real w hc)) copy atq read')
    am_refl am_refl same
  obtain ⟨t,ht,lt⟩ := cd_mul w (rc_succ hr rl) ha
  obtain ⟨K',hK,qk⟩ := cd_mul w hq hk
  have bound : BEBox Q e o K' t n u := by
    refine be_stride w mid hq nq hk ht qk hn nn ?_ atq
    rintro m v hm ⟨f',_,_,qm,fn,_⟩
    refine bjt_prefix w (bo_layer w data path).2 mid hp hb rel hr br rl hk ha lt hm ?_
    intro i z hi im
    obtain ⟨g',_,qi⟩ := cd_mul w hq hi
    exact earlier i z g' hi qi (within_trans w (be_mono w hq im qi qm) fn)
  obtain ⟨J',_,sK⟩ := cd_mul w hs hK
  obtain ⟨T',_,st⟩ := cd_mul w hs ht
  obtain ⟨D',_,qg⟩ := cd_mul w hq hg
  have cost := be_mono w ha le (aq_comm w (am_compose w sx lt st) (cd_axis w ha))
    (aq_comm w (am_compose w (aq_comm w dy (cd_axis w hq)) da qg) (cd_axis w ha))
  exact be_reduce w hq nq (count_mul w hs hk sk) hg hn
    (bo_signed w (bo_sum_data w (bo_layer w dst more).2) read)
    (packet_commute w sk qk sK) qg
    (be_more w hn cost (be_extend w hs sK st (be_times w unit cz am_one_left bound)))

#print axioms bjt_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
