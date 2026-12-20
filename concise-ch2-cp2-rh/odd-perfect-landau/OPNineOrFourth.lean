import OPTriplePower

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

/-- If the exceptional exponent is one, the remaining square m has
    a prime dividing both m and its divisor sum. Indeed the common
    multiplier in the two complementary equations cannot be a unit. -/
theorem op_square_common (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hq : CountPrime Q e o q)
    (base : DivisorRead Q e o m j u) (qm : am_mul Q e o q m n)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (qv : am_mul Q e o q v u) (rv : am_mul Q e o r v m) :
    ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z m ∧ CountDvd Q e o z u := by
  have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w rv).mpr (.inr vo))
  have ve : ¬ SameRow Q v e := by
    intro ve
    have uq := am_congr w qv (am_one_right w (cd_axis w hq.1)) am_refl ve
    exact op_complement w two read odd perfect hq base qm
      ⟨(count_read_counts w base.2).2.2,fun uo => hq.2.1 (am_trans (am_rev uq) uo),
        fun ue => hq.2.2.1 (am_trans (am_rev uq) ue),
        fun x y hx hy xy => hq.2.2.2 x y hx hy (am_move w xy am_refl am_refl uq)⟩
  obtain ⟨z,hz,zv⟩ := count_prime_factor w hv nv ve
  exact ⟨z,hz,cd_trans w zv ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩,
    cd_trans w zv ⟨q,hq.1,aq_comm w qv (cd_axis w hv)⟩⟩

/-- Either nine divides the odd perfect count or some prime fourth
    power divides it. With no fourth power, a contribution inside the
    square complement connects two primes of multiplicity exactly two. -/
theorem op_nine_or_fourth (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    (∃ a, am_mul Q e o t t a ∧ CountDvd Q e o a n) ∨
    ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n := by
  obtain ⟨q,k,a,m,y,h,b,j,u,r,v,hq,tk,_,_,ke,_,pow,am,free,_,_,_,base,hr,hv,_,av,rv,only⟩ :=
    op_special w two three four read odd perfect
  rcases hs_row_cases w k e with same|ne
  · have aq := rpow_congr w pow (rpow_one w (cd_axis w hq.1)) am_refl same
    have qm := am_move w am aq am_refl am_refl
    obtain ⟨z,hz,zm,zu⟩ := op_square_common w two read odd perfect hq base qm hr hv
      (am_move w av aq am_refl am_refl) rv
    obtain ⟨p,i,g,h',b',hp,pm,_,ti,pi,power,zb⟩ := op_donor w base hz zu
    have hd := rc_succ (count_one w) two
    have mn : CountDvd Q e o m n := ⟨q,hq.1,aq_comm w qm (cd_axis w (count_read_counts w base.2).1)⟩
    have pq : ¬ SameRow Q p q := fun eq => free (cd_move w pm eq am_refl)
    have zq : ¬ SameRow Q z q := fun eq => free (cd_move w zm eq am_refl)
    have missing := (multiplicity_power w hq pow p).2 (fun qp => pq (am_rev qp))
    have ti' := tally_product w missing ti am
      (((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1)
    have di := (cd_decide w hd (tally_output w (hit_weight w p) ti')).resolve_right
      (fun oi => pq ((only p i hp ti').mp oi))
    rcases (op_even_power w two three four hp (cd_trans w pm mn) ti' di).2 with id|⟨x,px,xn⟩
    · obtain ⟨j',tj⟩ := tally_exists w (hit_weight w z) (count_read_counts w read.2).1 read.1
      have dj := (cd_decide w hd (tally_output w (hit_weight w z) tj)).resolve_right
        (fun oj => zq ((only z j' hz tj).mp oj))
      have zn := cd_trans w zm mn
      rcases (op_even_power w two three four hz zn tj dj).2 with jd|⟨x,zx,xn⟩
      · exact .inl (op_nine w two three four read odd perfect
          (op_two_squares w two three read perfect hp pi power id hz zb zn tj jd))
      exact .inr ⟨z,x,hz,zx,xn⟩
    exact .inr ⟨p,x,hp,px,xn⟩
  obtain ⟨x,qx,xn⟩ := op_high_power w two three four hq tk ne ke
  exact .inr ⟨q,x,hq,qx,xn⟩

#print axioms op_square_common
#print axioms op_nine_or_fourth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
