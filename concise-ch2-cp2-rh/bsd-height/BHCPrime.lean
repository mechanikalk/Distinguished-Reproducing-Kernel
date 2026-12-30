import BHCTrace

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

variable {g h A B C E F G H J L N R S T U V W Y Z : X}

/-- An odd prime dividing the numerator divides neither input
    nor three. A divisor of b would divide a, and a divisor of a
    would divide twelve. -/
theorem bhc_legs (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hq : CountPrime Q e o q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (cop : CountCoprime Q e o a b)
    (free : ¬ CountDvd Q e o q a)
    (aa : am_mul Q e o a a A) (bb : am_mul Q e o b b B)
    (AA : am_mul Q e o A A S) (BB : am_mul Q e o B B R)
    (kR : am_mul Q e o k R Z) (gap : BHGap Q e o S Z N)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p n)
    (pN : CountDvd Q e o p N) :
    (¬ CountDvd Q e o p a) ∧ (¬ CountDvd Q e o p b) ∧ ¬ CountDvd Q e o p q := by
  have hA := count_mul w ha ha aa
  have hB := count_mul w hb hb bb
  have hR := count_mul w hB hB BB
  have hj := count_mul w hn hn nn
  have hk := count_mul w hq.1 hj qj
  have root := (bhc_square w hp hA AA).trans (bhc_square w hp ha aa)
  have side := (bhc_square w hp hB BB).trans (bhc_square w hp hb bb)
  have same := root.symm.trans (bhc_gap w (count_mul w hA hA AA)
    (count_mul w hk hR kR) hp.1 gap pN)
  have nb : ¬ CountDvd Q e o p b := by
    intro pb
    have pZ := cd_trans w (side.mpr pb) (show CountDvd Q e o R Z from
      ⟨k,hk,aq_comm w kR (cd_axis w hR)⟩)
    exact hp.2.2.1 (cop p hp.1 (same.mpr pZ) pb)
  have na : ¬ CountDvd Q e o p a := by
    intro pa
    have pk := (count_euclid w hp hk hR kR (same.mp pa)).resolve_right
      (fun pr => nb (side.mp pr))
    have pq := (count_euclid w hp hq.1 hj qj pk).resolve_right
      (fun pj => odd ((bhc_square w hp hn nn).mp pj))
    exact free (cd_move w pa (bhc_prime w hp hq pq) am_refl)
  exact ⟨na,nb,fun pq => na (same.mpr (cd_trans w (cd_trans w pq ⟨j,hj,qj⟩) ⟨R,hR,kR⟩))⟩

/-- The denominator 2abC has no odd prime factor in common with
    the numerator. Such a prime would divide C, then U, and then 3B². -/
theorem bhc_common (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (form : BHForm Q e o q a b A B C) (num : BHNum Q e o k A B N)
    (ab : am_mul Q e o a b l) (lc : am_mul Q e o l C m) (nt : am_mul Q e o n m t)
    (hp : CountPrime Q e o p) (pN : CountDvd Q e o p N) (pt : CountDvd Q e o p t)
    (odd : ¬ CountDvd Q e o p n) : False := by
  have hn := rc_succ (count_one w) two
  have hq := count_prime_three w two (an_swap w en)
  have free := bhc_three w hq form
  obtain ⟨ha,hb,hC,_,_,cop,aa,bb,F,U,V,R,T,H,qB,FU,UU,BB,qR,VT,CC⟩ := form
  obtain ⟨S,R',Z,AA,BB',kR',gap⟩ := num
  have kR := am_move w kR' am_refl (am_congr w BB' BB am_refl am_refl) am_refl
  obtain ⟨na,nb,nq⟩ := bhc_legs w hn hq nn qj ha hb cop free aa bb AA BB kR gap hp odd pN
  have hl := count_mul w ha hb ab
  have pm := (count_euclid w hp hn (count_mul w hl hC lc) nt pt).resolve_left odd
  have pC := (count_euclid w hp hl hC lc pm).resolve_left
    (fun pl => nb ((count_euclid w hp ha hb ab pl).resolve_left na))
  obtain ⟨L,G,W,UA,nL,SH,ZG⟩ := bhc_trace w two en nn qj qB FU UU BB qR VT AA kR
  have pG := bhc_cross w gap SH ZG pN ((bhc_square w hp hC CC).mpr pC)
  have hA := count_mul w ha ha aa
  have hB := count_mul w hb hb bb
  obtain ⟨z,Fz⟩ := (an_group w).reversible.onto F o
  have hU := whole_sub w hA (count_mul w hq.1 hB qB) Fz (ro_back w (an_swap w FU) Fz)
  have pL := (bp_even_product w hp (.inl hn) (whole_mul w hU (.inl hA) UA) nL pG).resolve_left
    (fun div => odd (bp_even_count w hp hn div))
  have pU := (bp_even_product w hp hU (.inl hA) UA pL).resolve_right
    (fun div => na ((bhc_square w hp ha aa).mp (bp_even_count w hp hA div)))
  have hR := count_mul w hB hB BB
  have pT := bp_even_diff w (bhc_signed ((bhc_square w hp hC CC).mpr pC))
    (bp_even_times w pU hU UU) (an_swap w VT)
  have pR := (count_euclid w hp hq.1 hR qR
    (bp_even_count w hp (count_mul w hq.1 hR qR) pT)).resolve_left nq
  exact nb ((bhc_square w hp hb bb).mp ((bhc_square w hp hB BB).mp pR))

#print axioms bhc_legs
#print axioms bhc_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
