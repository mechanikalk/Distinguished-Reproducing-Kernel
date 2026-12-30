import OPRowValues

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A prime of class one modulo three has a positive predecessor.
    The predecessor cannot be three, since four is twice two.
    It must therefore reach at least twice three. -/
theorem op_at_least_seven (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o t p e) :
    Within Q e o r p := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have et : Smaller Q e o e t := ⟨d,hd,roc_live w (count_one w) two,an_swap w three⟩
  obtain ⟨k,x,hk,tk,xe⟩ := (count_class_quotient w ht.1 ht.2.1 (count_one w) et).mp pe
  have nx : ¬ SameRow Q x o := fun xo => hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  have xt : ¬ SameRow Q x t := by
    intro same
    have lp := (an_group w).single four ((ag_rows w same am_refl am_refl).mp xe)
    have ne : ¬ SameRow Q d e := fun de => am_one_live w
      (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)
    exact (hp.2.2.2 d d hd hd (am_move w (op_four w two three four) am_refl am_refl lp)).elim ne ne
  obtain ⟨i,six⟩ := (an_group w).reversible.toProbeSum.total t t
  have ir := bezout_translate w four six seven
  exact (op_shift w (an_swap w ir) (an_swap w xe)).mpr (op_twice w ht.1 nx ⟨k,hk,tk⟩ xt six)

/-- If every prime divisor reaches both bounds, a split into
    nonunits would reach their product. -/
theorem op_low_prime (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (hr : rc_count Q e o r) (rk : am_mul Q e o r k u) (nu : Smaller Q e o n u)
    (bound : ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
      Within Q e o r p ∧ Within Q e o k p) : CountPrime Q e o n := by
  apply (count_split w hn nn ne).resolve_right
  rintro ⟨x,y,hx,hy,xy,xe,ye⟩
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx (fun xo => nn ((am_zero w xy).mpr (.inl xo))) xe
  obtain ⟨q,hq,qy⟩ := count_prime_factor w hy (fun yo => nn ((am_zero w xy).mpr (.inr yo))) ye
  have rp := (bound p hp (cd_trans w px ⟨y,hy,xy⟩)).1
  have kq := (bound q hq (cd_trans w qy ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩)).2
  have rx := within_trans w rp (divisor_within w hp.1 (fun xo => nn ((am_zero w xy).mpr (.inl xo))) px)
  have ky := within_trans w kq (divisor_within w hq.1 (fun yo => nn ((am_zero w xy).mpr (.inr yo))) qy)
  obtain ⟨a,_,ry⟩ := cd_mul w hr hy
  exact read_no_back w nu (within_trans w (op_within_mul w hr ky rk ry)
    (op_within_mul w hy rx (aq_comm w ry (cd_axis w hy)) (aq_comm w xy (cd_axis w hy))))

#print axioms op_at_least_seven
#print axioms op_low_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
