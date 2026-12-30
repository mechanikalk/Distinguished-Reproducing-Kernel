import AbcSecondLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l n r t x y : X}

theorem abc_leg_two_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) : CountPrime Q e o d := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨rc_succ (count_one w) two,roc_live w (count_one w) two,
    fun de => am_one_live w (rc_injective w two zero de),
    fun _ _ ha hb => factor_two w ha hb two⟩

/-- Coprimality prevents two from dividing both original summands. -/
theorem abc_one_odd (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d) :
    (¬ CountDvd Q e o d b) ∨ (¬ CountDvd Q e o d a) := by
  have pd := abc_leg_two_prime w two
  rcases cd_decide w pd.1 point.2.1 with db|odd
  · exact .inr (fun da => pd.2.2.1 (point.2.2.2.2.1 d pd.1 da db))
  exact .inl odd

/-- For an odd gap b, the sum a+c = 2a+b is odd too. Neither factor
    of b(a+c) shares a prime with a or c, so the two legs are coprime. -/
theorem abc_odd_leg (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) (plus : IntrinsicSum Q a c l)
    (bl : am_mul Q e o b l x) (ac : am_mul Q e o a c t) (dt : am_mul Q e o d t y) :
    CountCoprime Q e o x y := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,_,cop,sum,_⟩ := point
  have pd := abc_leg_two_prime w two
  have hl := count_add w ha hc plus
  have ht := count_mul w ha hc ac
  have ny := aq_live w dt pd.2.1 (aq_live w ac na nc)
  have oddSum : ¬ CountDvd Q e o d l := by
    intro dl
    obtain ⟨u,_,da⟩ := cd_mul w pd.1 ha
    have bu := az_rotate w (an_swap w sum) ((ri_double w two).mp da) (an_swap w plus)
    exact odd (cd_diff w pd.1 hb ⟨a,ha,da⟩ dl (an_swap w bu))
  obtain ⟨acop,bcop⟩ := abc_support_coprime w ha hb sum cop
  obtain ⟨alop,clop⟩ := abc_support_coprime w ha hc plus acop
  intro h hh hx hy
  rcases hs_row_cases w h e with he|ne
  · exact he
  have nh : ¬ SameRow Q h o := by
    obtain ⟨k,_,hk⟩ := hy
    exact fun ho => ny ((am_zero w hk).mpr (.inl ho))
  obtain ⟨p,hp,ph⟩ := count_prime_factor w hh nh ne
  have px := cd_trans w ph hx
  have py := cd_trans w ph hy
  rcases count_euclid w hp pd.1 ht dt py with divTwo|pt
  · have dx := cd_move w px (am_rev (abc_prime_equal w pd hp divTwo)) am_refl
    exact ((count_euclid w pd hb hl bl dx).elim odd oddSum).elim
  rcases count_euclid w hp ha hc ac pt with pa|pc
  · rcases count_euclid w hp hb hl bl px with pb|pl
    · exact (hp.2.2.1 (cop p hp.1 pa pb)).elim
    exact (hp.2.2.1 (alop p hp.1 pa pl)).elim
  rcases count_euclid w hp hb hl bl px with pb|pl
  · exact (hp.2.2.1 (bcop p hp.1 pb pc)).elim
  exact (hp.2.2.1 (clop p hp.1 pc pl)).elim

#print axioms abc_leg_two_prime
#print axioms abc_one_odd
#print axioms abc_odd_leg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
