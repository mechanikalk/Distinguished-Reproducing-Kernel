import BFCandidates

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

/-- A signed count in the nonnegative cone is already a count. -/
theorem bf_count_nonnegative (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (pos : ro_real_square Q e o x) : rc_count Q e o x := by
  rcases hx with h|⟨y,hy,yx⟩
  · exact h
  exact rc_null (ro_proper w (roc_nonnegative w hy) pos yx).2

/-- Use the scaled gcd property at multiplier x. A divisor a of bx
    that is coprime to b divides x. -/
theorem bf_count_cancel (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hx : rc_count Q e o x)
    (cop : CountCoprime Q e o a b) (bx : am_mul Q e o b x y)
    (ay : CountDvd Q e o a y) : CountDvd Q e o a x := by
  obtain ⟨d,hd,da,db,scale⟩ := count_gcd w ha hb
  have de := cop d hd da db
  obtain ⟨u,_,au⟩ := cd_mul w ha hx
  have rx := cd_axis w hx
  exact scale a x u y x ha hx (aq_comm w au rx) (aq_comm w bx rx)
    (am_move w (am_one_right w rx) am_refl (am_rev de) am_refl) ⟨x,hx,au⟩ ay

/-- Squaring one factor preserves coprimality with the other. -/
theorem bf_count_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (cop : CountCoprime Q e o a b)
    (aa : am_mul Q e o a a x) : CountCoprime Q e o b x := by
  intro c hc cb cx
  have ca : CountCoprime Q e o c a := fun z hz zc za => cop z hz za (cd_trans w zc cb)
  exact cop c hc (bf_count_cancel w hc ha ha ca aa cx) cb

/-- Remove a common count g from the signed clearing of a nonnegative
    rational row. A common factor c of the two quotients would make gc
    another common divisor of the original pair. -/
theorem bf_count_reduce (w : rw_marked Q e o f M D P)
    (rr : ZRational Q e o r) (pos : ro_real_square Q e o r) :
    ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      CountCoprime Q e o a b ∧ am_mul Q e o b r a := by
  obtain ⟨d,n,hd,nd,wn,dr⟩ := rr
  have hn := bf_count_nonnegative w wn (ro_product w (roc_nonnegative w hd) pos dr)
  obtain ⟨g,gcd⟩ := count_gcd w hn hd
  obtain ⟨a,ha,ga⟩ := gcd.2.1
  obtain ⟨b,hb,gb⟩ := gcd.2.2.1
  have ng := fun go' => nd ((am_zero w gb).mpr (.inl go'))
  have nb := fun bo => nd ((am_zero w gb).mpr (.inr bo))
  obtain ⟨z,br,_⟩ := am_total w (cd_axis w hb) r
  obtain ⟨_,gz,_⟩ := am_total w (cd_axis w gcd.1) z
  have za := (am_cancel w ng gz ga).mpr (am_rev (am_assoc w gb br dr gz))
  refine ⟨a,b,ha,hb,nb,?_,am_move w br am_refl am_refl za⟩
  rintro c hc ⟨x,hx,cx⟩ ⟨y,hy,cy⟩
  obtain ⟨j,hj,gc⟩ := cd_mul w gcd.1 hc
  have jg := count_greatest w gcd hj ⟨x,hx,am_compose w gc cx ga⟩
    ⟨y,hy,am_compose w gc cy gb⟩
  exact (am_cancel w ng gc (am_one_right w (cd_axis w gcd.1))).mpr
    (cd_antisymm w jg ⟨c,hc,gc⟩)

/-- A rational square admits a ratio of two coprime count squares. -/
theorem bf_count_slope (w : rw_marked Q e o f M D P) (sq : BPSquare Q e o u) :
    ∃ d p x y, rc_count Q e o d ∧ am_mul Q e o d d x ∧
      rc_count Q e o x ∧ rc_count Q e o y ∧ CountCoprime Q e o x y ∧
      am_mul Q e o p p y ∧ am_mul Q e o x u y := by
  obtain ⟨m,rm,mm⟩ := sq
  have root : ∃ v, ZRational Q e o v ∧ ro_real_square Q e o v ∧ am_mul Q e o v v u := by
    rcases rr_sign w (zr_real w rm) with pm|⟨v,pv,mv⟩
    · exact ⟨m,rm,pm,mm⟩
    exact ⟨v,zr_neg w rm mv,pv,bs_neg_sq w mm mv⟩
  obtain ⟨v,rv,pv,vv⟩ := root
  obtain ⟨p,d,hp,hd,_,cop,dv⟩ := bf_count_reduce w rv pv
  obtain ⟨x,hx,dd⟩ := cd_mul w hd hd
  obtain ⟨y,xu,_⟩ := am_total w (cd_axis w hx) u
  have pp := aq_quad w dd vv dv dv xu
  have yx := bf_count_square w hd (bf_count_square w hp cop pp) dd
  exact ⟨d,p,x,y,hd,dd,hx,count_mul w hp hp pp,fun z hz zx zy => yx z hz zy zx,pp,xu⟩

#print axioms bf_count_nonnegative
#print axioms bf_count_cancel
#print axioms bf_count_square
#print axioms bf_count_reduce
#print axioms bf_count_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
