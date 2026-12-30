import OPPowerSearch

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

/-- A divisor of x(x+1)+1 in the unit class modulo three can have
    only prime factors in that same class. -/
theorem op_low_hit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e y)
    (xy : am_mul Q e o x y z) (ze : IntrinsicSum Q z e u)
    (nu : CountDvd Q e o n u) (ne : CongruentCount Q e o t n e)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) : CongruentCount Q e o t p e := by
  have ht := count_prime_three w two three
  apply (op_triple_class w two three hp hx xe xy ze (cd_trans w pn nu)).resolve_left
  intro pt
  obtain ⟨k,hk,tk⟩ := residue_dvd_transport w ht.1 ne (cd_move w pn pt am_refl)
  exact ht.2.2.1 (factor_one w ht.1 hk tk).1

/-- Every prime of sixty-one divides C(13). Seven already divides
    13+1, so cannot divide C(13). The next possible class starts at
    ten, and seven times ten exceeds sixty-one. -/
theorem op_low_sixty_one (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (hi : rc_count Q e o i) (ir : IntrinsicSum Q i e r) (ten : IntrinsicSum Q r t k)
    (sixty : am_mul Q e o i k a) (step : IntrinsicSum Q a e b)
    (hm : rc_count Q e o m) (mx : IntrinsicSum Q m e x) (rr : IntrinsicSum Q r r x)
    (prod : am_mul Q e o m x y) (ye : IntrinsicSum Q y e z) (tb : am_mul Q e o t b z)
    (re : CongruentCount Q e o t r e) (be : CongruentCount Q e o t b e) :
    CountPrime Q e o b := by
  have ht := count_prime_three w two three
  have hr := op_seven_prime w two three four seven
  have hk := count_add w hr.1 ht.1 ten
  have ha := count_mul w hi hk sixty
  have ni : ¬ SameRow Q i o := fun io => hr.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ir)))
  have nk : ¬ SameRow Q k o := fun ko => hr.2.1
    (ro_proper w (roc_nonnegative w hr.1) (roc_nonnegative w ht.1)
      ((ag_rows w am_refl am_refl ko).mp ten)).1
  have ne : ¬ SameRow Q b e := fun eq => aq_live w sixty ni nk
    (rc_injective w step ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨u,_,rk⟩ := cd_mul w hr.1 hk
  have ak := ad_right w (an_group w) ir sixty am_one_left rk
  obtain ⟨v,it⟩ := (an_group w).reversible.toProbeSum.total i t
  have vk := bezout_translate w ir (an_swap w it) (an_swap w ten)
  have nv : ¬ SameRow Q v o := fun vo => ni
    (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w ht.1)
      ((ag_rows w am_refl am_refl vo).mp it)).1
  have bu : Smaller Q e o b u := ⟨v,count_add w hi ht.1 it,nv,bezout_translate w (an_swap w vk) step ak⟩
  apply op_low_prime w (rc_succ ha step) (roc_live w ha step) ne hr.1 rk bu
  intro p hp pb
  have bz : CountDvd Q e o b z := ⟨t,ht.1,aq_comm w tb (cd_axis w (rc_succ ha step))⟩
  have pe := op_low_hit w two three hm mx prod ye bz be hp pb
  have rp := op_at_least_seven w two three four seven hp pe
  obtain ⟨h,hh,rh⟩ := id rp
  have nh : ¬ SameRow Q h o := by
    intro ho
    have rz := cd_move w (cd_trans w pb bz) (am_rev ((rc_add_zero w ho).mp rh)) am_refl
    have rx := cd_add w (cd_self w hr.1) (cd_self w hr.1) rr
    have ry := cd_trans w rx (show CountDvd Q e o x y from ⟨m,hm,aq_comm w prod (cd_axis w (rc_succ hm mx))⟩)
    obtain ⟨j,hj,rj⟩ := cd_diff w hr.1 (count_one w) ry rz ye
    exact hr.2.2.1 (factor_one w hr.1 hj rj).1
  have th := residue_gap_dvd w ht.1 hh rh (residue_trans w ht.1 re (residue_symm pe))
  exact ⟨rp,(op_shift w ten rh).mpr (divisor_within w ht.1 nh th)⟩

#print axioms op_low_hit
#print axioms op_low_sixty_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
