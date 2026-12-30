import BFCountClear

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

/-- The common divisor g of ab and H is coprime to b. Indeed a
    common divisor of g,b would divide a², which is coprime to b.
    The cleared equation now lets us cancel b twice from g ∣ b²k. -/
theorem bf_count_divisor (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b i)
    (aa : am_mul Q e o a a j) (hk : rc_count Q e o k)
    (bk : am_mul Q e o b k c) (bc : am_mul Q e o b c l)
    (law : ∀ z, rc_count Q e o z → CountDvd Q e o z i → CountDvd Q e o z H →
      (CountDvd Q e o z b → CountDvd Q e o z j) ∧
      (CountDvd Q e o z j → CountDvd Q e o z l))
    (hg : rc_count Q e o g) (gi : CountDvd Q e o g i) (gH : CountDvd Q e o g H) :
    CountDvd Q e o g k := by
  have cop' : CountCoprime Q e o g b := by
    intro z hz zg zb
    have zj := (law z hz (cd_trans w zg gi) (cd_trans w zg gH)).1 zb
    exact bf_count_square w ha cop aa z hz zb zj
  have ga := bf_count_cancel w hg hb ha cop' (aq_comm w ab (cd_axis w hb)) gi
  have gl := (law g hg gi gH).2 (cd_trans w ga ⟨a,ha,aa⟩)
  have gc := bf_count_cancel w hg hb (count_mul w hb hk bk) cop' bc gl
  exact bf_count_cancel w hg hb hk cop' bk gc

/-- From br = a and ab = g d² read r as g times the square of d/b. -/
theorem bf_count_return (w : rw_marked Q e o f M D P)
    (nr : ¬ SameRow Q r o) (rr : ZRational Q e o r)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (br : am_mul Q e o b r a) (ab : am_mul Q e o a b i)
    (hg : rc_count Q e o g) (hd : rc_count Q e o d)
    (dd : am_mul Q e o d d x) (gx : am_mul Q e o g x i) : BFBy Q e o g r := by
  have ni := aq_live w ab (aq_live w br nb nr) nb
  have ng := fun go' => ni ((am_zero w gx).mpr (.inl go'))
  obtain ⟨z,zg⟩ := ap_divide w (cd_axis w hg) (zr_axis w rr) ng
  have gz := aq_comm w zg (cd_axis w hg)
  obtain ⟨j,hj,bb⟩ := cd_mul w hb hb
  have jr := am_compose w bb br (aq_comm w ab (cd_axis w hb))
  obtain ⟨_,jz,_⟩ := am_total w (cd_axis w hj) z
  have eq := (am_cancel w ng (raq_cross w jz gz jr) gx).mpr am_refl
  exact ⟨z,bp_square_distance w (zr_whole w (.inl hb)) (zr_whole w (.inl hd)) nb bb
    (am_move w jz am_refl am_refl eq) dd,gz⟩

/-- Both tests force the same list of square classes. Reducing the
    slope separately supplies a square count x with ab = gx and g ∣ k. -/
theorem bf_count (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o h) (nr : ¬ SameRow Q r o)
    (pos : ro_real_square Q e o r) (ht : am_mul Q e o r t k)
    (hk : rc_count Q e o k) (rr : ZRational Q e o r)
    (sq : BPSquare Q e o u) (test : BFTest Q h k r t u) :
    ∃ g, rc_count Q e o g ∧ CountDvd Q e o g k ∧ BFBy Q e o g r := by
  obtain ⟨a,b,ha,hb,nb,cop,br⟩ := bf_count_reduce w rr pos
  obtain ⟨d,_,x,y,hd,dd,hx,hy,free,_,xu⟩ := bf_count_slope w sq
  obtain ⟨v,rv,vv⟩ := sq
  obtain ⟨i,hi,ab⟩ := cd_mul w ha hb
  obtain ⟨j,_,aa⟩ := cd_mul w ha ha
  obtain ⟨c,hc,bk⟩ := cd_mul w hb hk
  obtain ⟨l,_,bc⟩ := cd_mul w hb hc
  obtain ⟨H,iu,_⟩ := am_total w (cd_axis w hi) u
  obtain ⟨hH,law⟩ := bf_count_clear w hr hk br ht test ha hb ab aa bk bc iu
    ⟨v,zr_real w rv,vv⟩
  obtain ⟨g,hg,gx,gH⟩ := bf_count_common w hx hy free xu hi hH iu
  exact ⟨g,hg,bf_count_divisor w ha hb cop ab aa hk bk bc law hg ⟨x,hx,gx⟩ gH,
    bf_count_return w nr rr hb nb br ab hg hd dd gx⟩

#print axioms bf_count_divisor
#print axioms bf_count_return
#print axioms bf_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
