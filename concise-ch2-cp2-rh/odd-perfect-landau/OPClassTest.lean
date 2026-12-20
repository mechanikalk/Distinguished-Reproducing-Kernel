import OPClassSkip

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

/-- In this interval every nonunit divisor in the unit class
    is the whole norm. No primality assumption on the divisor. -/
theorem op_class_whole (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (dt : am_mul Q e o d t x) (tt : am_mul Q e o t t u)
    (de : IntrinsicSum Q d e r) (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e k)
    (gr : am_mul Q e o g r y) (yu : Within Q e o y u)
    (kk : am_mul Q e o k k h) (kd : am_mul Q e o k d l)
    (uh : IntrinsicSum Q u h m) (ml : Within Q e o m l)
    (hp : rc_count Q e o p) (pe : ¬ SameRow Q p e) (pb : CountDvd Q e o p b)
    (pd : CongruentCount Q e o d p e) : SameRow Q p b := by
  obtain ⟨q,hq,pq⟩ := pb
  rcases hs_row_cases w q e with qe|ne
  · exact am_rev (am_congr w pq (am_one_right w (cd_axis w hp)) am_refl qe)
  obtain ⟨i,j,s,c,v,hi,ni,hj,nj,hs,ns,sum,sd,ij,vs⟩ :=
    op_class_pair w hx xx ae hp pe hq ne pq hd nd ht dt tt pd
  rcases op_class_sides w hi hj hs ns sum sd ij vs hd nd (rc_succ hg ge) kk kd uh ml with ik|jk
  · exact (op_class_skip w hi ni hs ns sum sd ij vs hd de hg ge gr yu kk kd uh ml ik).elim
  exact (op_class_skip w hj nj hs ns (an_swap w sum) sd (aq_comm w ij (cd_axis w hj))
    vs hd de hg ge gr yu kk kd uh ml jk).elim

/-- It suffices to find one prime factor in the unit class, even
    when d is smaller than the square of the complementary input. -/
theorem op_class_test (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (dt : am_mul Q e o d t x) (tt : am_mul Q e o t t u)
    (de : IntrinsicSum Q d e r) (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e k)
    (gr : am_mul Q e o g r y) (yu : Within Q e o y u)
    (kk : am_mul Q e o k k h) (kd : am_mul Q e o k d l)
    (uh : IntrinsicSum Q u h m) (ml : Within Q e o m l) :
    CountPrime Q e o b ↔
      ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e := by
  constructor
  · intro prime
    obtain ⟨i,hi,di⟩ := cd_trans w (show CountDvd Q e o d x from ⟨t,ht,dt⟩) ⟨x,hx,xx⟩
    exact ⟨b,prime,cd_self w prime.1,
      residue_symm (residue_add_multiple w (count_one w) hd nd hi di (an_swap w ae))⟩
  rintro ⟨p,hp,pb,pd⟩
  have eq := op_class_whole w hx xx ae hd nd ht dt tt de hg ge gr yu kk kd uh ml hp.1 hp.2.2.1 pb pd
  have ha := count_mul w hx hx xx
  exact ⟨rc_succ ha ae,roc_live w ha ae,fun be => hp.2.2.1 (am_trans eq be),
    fun i j hi hj ij => hp.2.2.2 i j hi hj (am_move w ij am_refl am_refl (am_rev eq))⟩

#print axioms op_class_whole
#print axioms op_class_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
