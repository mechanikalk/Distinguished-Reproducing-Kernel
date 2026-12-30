import CountNormFactors
import CountField

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i n q x y : X}

/-- If a count prime remains prime on the Gaussian grid, two nonzero
    norms cannot differ by that factor. Removing a pair from qx gives
    x = qb with b a smaller norm. Repeat on b and x. -/
theorem bp_norm_descent (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : CountPrime Q e o q) (prime : PrimeEquation Q e o i q)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (sx : SignedSquares Q e o x)
    (qx : am_mul Q e o q x y) (sy : SignedSquares Q e o y) : False := by
  refine row_count_descent w (fun t => (¬ SameRow Q t o) → SignedSquares Q e o t →
    ∀ u, am_mul Q e o q t u → SignedSquares Q e o u → False) ?_ hx nx sx y qx sy
  intro t ht ih nt st u qt su
  obtain ⟨r,b,_,hb,qr,qb,sb⟩ := norm_remove_pair w hi hq prime su ⟨t,ht,qt⟩
  have rt := (am_cancel w hq.2.1 qr qt).mpr am_refl
  have bt := am_move w qb am_refl am_refl rt
  have drop := cd_drop w hb hq.1 nt (aq_comm w bt (cd_axis w hb)) hq.2.2.1
  exact ih b hb drop (fun bo => nt ((am_zero w bt).mpr (.inr bo))) sb t bt st

/-- Clearing a rational square root of three would make the square of
    its denominator and the square of its signed numerator such a pair. -/
theorem bp_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e q)
    (ra : ZRational Q e o a) (aa : am_mul Q e o a a q) : False := by
  obtain ⟨d,m,hd,nd,hm,da⟩ := ra
  obtain ⟨x,hx,dd⟩ := cd_mul w hd hd
  obtain ⟨y,mm,_⟩ := am_total w (am_star_axis w (whole_real w hm)) m
  have sy : SignedSquares Q e o y :=
    ⟨m,o,y,o,hm,.inl (rc_null am_refl),mm,am_zero_left,
      (rc_add_zero w am_refl).mpr am_refl⟩
  have hq := count_prime_three w two three
  have qx := aq_comm w (aq_quad w da da dd aa mm) (cd_axis w hq.1)
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total q e
  exact bp_norm_descent w hi hq
    (gaussian_prime_three w hi two three four) hx (aq_live w dd nd nd)
    (signed_squares_square w hd dd) qx sy

#print axioms bp_norm_descent
#print axioms bp_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
