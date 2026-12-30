import OPCharacter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two complementary inputs x+y=p give the same return test.
    The products px and py account for the two different squares. -/
theorem op_mirror (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (xy : IntrinsicSum Q x y p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (pb : CountDvd Q e o p b) : CountDvd Q e o p s := by
  obtain ⟨t,_,xt⟩ := cd_mul w hx hy
  obtain ⟨r,_,pr⟩ := cd_mul w hp hx
  obtain ⟨u,_,pu⟩ := cd_mul w hp hy
  have at' := ad_right w (an_group w) xy xx (aq_comm w xt (cd_axis w hy)) pr
  have tc := ad_right w (an_group w) xy xt yy pu
  obtain ⟨v,bu⟩ := (an_group w).reversible.toProbeSum.total b u
  have rs := raq_medial w ae tc at' (an_swap w ce) bu
  exact cd_diff w hp (rc_succ (count_mul w hy hy yy) ce) ⟨x,hx,pr⟩
    (cd_add w pb ⟨y,hy,pu⟩ bu) rs

/-- Reduce the input along its return gaps. A zero remainder would
    make the same divisor divide the unit. -/
theorem op_reduce_root (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (root : TurnRoot Q e o p) :
    ∃ y c s, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Smaller Q e o y p ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s := by
  obtain ⟨x,a,b,hx,xx,ae,pb⟩ := root
  obtain ⟨k,y,hk,hy,yp,l,pk,ly⟩ := residue_exists w hx hp np
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have yx := residue_add_multiple w hy hp np hk pk (an_swap w ly)
  have ca := residue_mul w hp np yx yx yy xx
  have sb := residue_add_right w hp np ca (count_one w) ce ae
  have ps := residue_dvd_transport w hp (residue_symm sb) pb
  refine ⟨y,c,s,hy,?_,yp,yy,ce,ps⟩
  intro yo
  have co := (am_zero w yy).mpr (.inl yo)
  have es := (rc_add_zero w co).mp (an_swap w ce)
  obtain ⟨v,hv,pv⟩ := cd_move w ps am_refl (am_rev es)
  exact ne (factor_one w hp hv pv).1

/-- The two complementary rows below an odd divisor cannot both be odd.
    Choose an even input without losing the specified divisor. -/
theorem op_even_divisor_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b := by
  obtain ⟨x,a,b,hx,nx,xp,xx,ae,pb⟩ := op_reduce_root w hp np ne root
  have hd := rc_succ (count_one w) two
  rcases cd_decide w hd hx with dx|ox
  · exact ⟨x,a,b,hx,nx,dx,xp,xx,ae,pb⟩
  obtain ⟨y,hy,ny,xy⟩ := xp
  have dy : CountDvd Q e o d y := by
    apply (cd_decide w hd hy).resolve_right
    intro oy
    have pd := residue_add w hd (roc_live w (count_one w) two)
      (op_odd w two hx ox) (op_odd w two hy oy) xy two
    exact odd (residue_dvd_transport w hd (residue_symm pd) (cd_self w hd))
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  exact ⟨y,c,s,hy,ny,dy,⟨x,hx,nx,an_swap w xy⟩,yy,ce,op_mirror w hp hx hy xy xx ae yy ce pb⟩

theorem op_even_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x a b, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o p b := by
  exact op_even_divisor_root w two hp.1 hp.2.1 hp.2.2.1 odd root

#print axioms op_mirror
#print axioms op_reduce_root
#print axioms op_even_divisor_root
#print axioms op_even_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
