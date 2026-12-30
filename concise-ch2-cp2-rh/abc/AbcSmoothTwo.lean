import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d n x y z : X}

/-- The quotient by a proper divisor has a prime factor. The support
    condition forces that factor to be two. -/
theorem abc_smooth_twice (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (support : AbcSmooth Q e o d n)
    (hx : rc_count Q e o x) (xn : CountDvd Q e o x n)
    (ne : ¬ SameRow Q x n) (dx : am_mul Q e o d x z) : CountDvd Q e o z n := by
  obtain ⟨q,hq,xq⟩ := xn
  have nq : ¬ SameRow Q q o := fun qo => support.2.1 ((am_zero w xq).mpr (.inr qo))
  have nonunit : ¬ SameRow Q q e := fun qe =>
    ne (am_congr w (am_one_right w (cd_axis w hx)) xq am_refl (am_rev qe))
  obtain ⟨p,hp,pq⟩ := count_prime_factor w hq nq nonunit
  have qx := aq_comm w xq (cd_axis w hq)
  have pd := support.2.2 p hp (cd_trans w pq ⟨x,hx,qx⟩)
  have dp := abc_prime_equal w (abc_leg_two_prime w two) hp pd
  exact abc_dvd_product w (cd_move w pq (am_rev dp) am_refl) (cd_self w hx) dx qx

/-- For two positive counts supported on two, their gcd cannot be
    proper in both, since its double would also divide both. -/
theorem abc_smooth_separate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (left : AbcSmooth Q e o d x)
    (right : AbcSmooth Q e o d y) (xy : Smaller Q e o x y)
    (dx : am_mul Q e o d x z) : Within Q e o z y := by
  obtain ⟨g,gcd⟩ := count_gcd w left.1 right.1
  have hd := rc_succ (count_one w) two
  have gy : ¬ SameRow Q g y := fun same =>
    read_no_back w xy (divisor_within w right.1 left.2.1 (cd_move w gcd.2.1 same am_refl))
  have gx : SameRow Q g x := by
    refine (hs_row_cases w g x).resolve_right ?_
    intro ne
    obtain ⟨q,_,gq⟩ := gcd.2.1
    have ng : ¬ SameRow Q g o := fun go => left.2.1 ((am_zero w gq).mpr (.inl go))
    obtain ⟨k,hk,dg⟩ := cd_mul w hd gcd.1
    have kx := abc_smooth_twice w two left gcd.1 gcd.2.1 ne dg
    have ky := abc_smooth_twice w two right gcd.1 gcd.2.2.1 gy dg
    have kg := count_greatest w gcd hk kx ky
    have gk : Smaller Q e o g k := ⟨g,gcd.1,ng,(ri_double w two).mp dg⟩
    exact read_no_back w gk (divisor_within w hk ng kg)
  have div := cd_move w gcd.2.2.1 gx am_refl
  exact divisor_within w (count_mul w hd left.1 dx) right.2.1
    (abc_smooth_twice w two right left.1 div (fun same => gy (am_trans gx same)) dx)

#print axioms abc_smooth_twice
#print axioms abc_smooth_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
