import BFCountReduce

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

variable {g h A B C G H J R S T U V W Y Z : X}

/-- A nonnegative difference of counts is a count. -/
theorem bf_count_difference (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (ab : IntrinsicSum Q a b c) (pos : ro_real_square Q e o a) : rc_count Q e o a := by
  obtain ⟨v,bv⟩ := (an_group w).reversible.onto b o
  exact bf_count_nonnegative w (whole_sub w hc hb bv (ro_back w ab bv)) pos

/-- Clear the two tests by i = ab. Write j = a², l = b²k and H = iu.
    In the first case j + l = H + ih. In the second j + ik = H + l.
    Both forms give the same implications for divisors of i and H. -/
theorem bf_count_clear (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k)
    (br : am_mul Q e o b r a) (rt : am_mul Q e o r t k)
    (test : BFTest Q h k r t u)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : am_mul Q e o a b i) (aa : am_mul Q e o a a j)
    (bk : am_mul Q e o b k c) (bc : am_mul Q e o b c l)
    (iu : am_mul Q e o i u H) (pu : ro_real_square Q e o u) :
    rc_count Q e o H ∧ ∀ g, rc_count Q e o g → CountDvd Q e o g i → CountDvd Q e o g H →
      (CountDvd Q e o g b → CountDvd Q e o g j) ∧
      (CountDvd Q e o g j → CountDvd Q e o g l) := by
  have hi := count_mul w ha hb ab
  have hj := count_mul w ha ha aa
  have hc := count_mul w hb hk bk
  have hl := count_mul w hb hc bc
  have pH := ro_product w (roc_nonnegative w hi) pu iu
  have ir := am_compose w ab br aa
  have it := am_compose w (aq_comm w ab (cd_axis w hb)) (am_compose w br rt bk) bc
  rcases test with ⟨v,rv,uv⟩|⟨v,rv,uv⟩
  · obtain ⟨m,hm,ih⟩ := cd_mul w hi hh
    obtain ⟨z,iv,_⟩ := am_total w (cd_axis w hi) v
    have jl := ag_distrib w rv ir it iv
    have Hm := ag_distrib w uv iu ih iv
    refine ⟨bf_count_difference w hm (count_add w hj hl jl) Hm pH,?_⟩
    intro g hg gi gH
    have gz := cd_add w gH (cd_trans w gi ⟨h,hh,ih⟩) Hm
    exact ⟨fun gb => cd_diff w hg hj (cd_trans w gb ⟨c,hc,bc⟩) gz (an_swap w jl),
      fun gj => cd_diff w hg hl gj gz jl⟩
  obtain ⟨m,hm,ik⟩ := cd_mul w hi hk
  obtain ⟨z,iv,_⟩ := am_total w (cd_axis w hi) v
  have jm := ag_distrib w rv ir ik iv
  have Hl := ag_distrib w uv iu it iv
  refine ⟨bf_count_difference w hl (count_add w hj hm jm) Hl pH,?_⟩
  intro g hg gi gH
  have gm := cd_trans w gi (show CountDvd Q e o i m from ⟨k,hk,ik⟩)
  exact ⟨fun gb => cd_diff w hg hj gm (cd_add w gH (cd_trans w gb ⟨c,hc,bc⟩) Hl)
    (an_swap w jm),fun gj => cd_diff w hg hl gH (cd_add w gj gm jm) Hl⟩

/-- If x u = y with coprime counts x,y, then x divides every count
    i with count reading H = i u. The resulting quotient g divides H. -/
theorem bf_count_common (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (cop : CountCoprime Q e o x y)
    (xu : am_mul Q e o x u y) (hi : rc_count Q e o i) (hH : rc_count Q e o H)
    (iu : am_mul Q e o i u H) :
    ∃ g, rc_count Q e o g ∧ am_mul Q e o g x i ∧ CountDvd Q e o g H := by
  obtain ⟨z,_,xH⟩ := cd_mul w hx hH
  have yi := aq_comm w (raq_cross w xu iu xH) (cd_axis w hy)
  obtain ⟨g,hg,xg⟩ := bf_count_cancel w hx hy hi cop yi ⟨H,hH,xH⟩
  have gx := aq_comm w xg (cd_axis w hg)
  obtain ⟨_,gy,_⟩ := am_total w (cd_axis w hg) y
  exact ⟨g,hg,gx,y,hy,am_move w gy am_refl am_refl (am_rev (am_assoc w gx xu iu gy))⟩

#print axioms bf_count_difference
#print axioms bf_count_clear
#print axioms bf_count_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
