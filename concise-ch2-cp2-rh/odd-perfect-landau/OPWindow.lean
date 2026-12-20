import OPDivisors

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

/-- A divisor of the current point returns at another point of the unit
    column precisely when the gap is a multiple of its norm. -/
theorem op_repeat (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z)
    (hg : Gaussian Q e o i g) (gz : Divides Q e o i g z) (gn : NormAt Q e o g n)
    (hy : rc_count Q e o y) (hd : rc_count Q e o d)
    (dy : IntrinsicSum Q d y x) (yi : IntrinsicSum Q y i v) :
    Divides Q e o i g v ↔ CountDvd Q e o n d := by
  have dv := az_rotate w dy yi xi
  have lin := multiples_linear w hi g
  have one := (unit_one w hi).1
  have rv := an_sum_axis w (cd_axis w hy) (turn_axis w hi) yi
  have scalar := op_scalar w hi hx xi hg gz gn hd
  exact ⟨fun gv => scalar.mp (linear_remainder w lin gz gv one
    (am_one_right w rv) (an_swap w dv)),fun nd =>
      linear_remainder w lin gz (scalar.mpr nd) one (am_one_right w (cd_axis w hd)) dv⟩

/-- Compare x+i with every earlier point separated from it by a positive
    count through m. A common Gaussian divisor must be a unit. -/
def OPSeparate (Q : X → X → Prop) (e o i x z m : X) : Prop :=
  ∀ y d v g, rc_count Q e o y → rc_count Q e o d → (¬ SameRow Q d o) →
    Within Q e o d m → IntrinsicSum Q d y x → IntrinsicSum Q y i v →
    Gaussian Q e o i g → Divides Q e o i g z → Divides Q e o i g v →
      LatticeUnit Q e o i g

/-- Test the very same Gaussian divisor at both points. Avoiding every
    small prime of the norm is equivalent to separation over this interval. -/
theorem op_window (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) (mx : Within Q e o m x) :
    OPSeparate Q e o i x z m ↔
      ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b := by
  constructor
  · intro sep p hp pm pb
    obtain ⟨y,hy,py⟩ := within_trans w pm mx
    obtain ⟨v,yi⟩ := (an_group w).reversible.toProbeSum.total y i
    obtain ⟨g,hg,gz,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp.1).2.2.mp pb
    have gv := (op_repeat w hi hx xi hg gz gp hy hp.1 py yi).mpr (cd_self w hp.1)
    have unit := sep y p v g hy hp.1 hp.2.1 pm py yi hg gz gv
    exact hp.2.2.1 (norm_unique w gp (unit_norm w hi unit))
  intro clear y d v g hy hd nd dm dy yi hg gz gv
  obtain ⟨n,gn,hn⟩ := gaussian_norm w hi hg
  rcases hs_row_cases w n e with ne|ne
  · exact (unit_iff_norm w hi hg).mpr (row_norm_transport w gn ne)
  have div := (op_repeat w hi hx xi hg gz gn hy hd dy yi).mp gv
  have nn : ¬ SameRow Q n o := by
    obtain ⟨_,_,prod⟩ := div
    exact fun no => nd ((am_zero w prod).mpr (.inl no))
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  have pm := within_trans w (divisor_within w hp.1 nd (cd_trans w pn div)) dm
  have zb := (op_line w hi hx xx ae xi).2.1
  exact (clear p hp pm (cd_trans w pn (op_norm_dvd w hi gz gn zb))).elim

/-- A prime value is equivalent to no return from any earlier point.
    Independently any prescribed length can be attained beyond that length. -/
theorem op_windows (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∀ x a b z, rc_count Q e o x → (¬ SameRow Q x o) → am_mul Q e o x x a →
      IntrinsicSum Q a e b → IntrinsicSum Q x i z →
        (CountPrime Q e o b ↔ OPSeparate Q e o i x z x)) ∧
    ∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
      IntrinsicSum Q x i z ∧ OPSeparate Q e o i x z m := by
  constructor
  · intro x a b z hx nx xx ae xi
    have self : Within Q e o x x := ⟨o,rc_null am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩
    exact (op_sieve w hx nx xx ae).trans (op_window w hi hx xx ae xi self).symm
  intro m hm
  obtain ⟨x,a,b,hx,lt,xx,ae,_,clear⟩ := op_avoid w hm
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  obtain ⟨k,hk,_,mk⟩ := id lt
  exact ⟨x,z,hx,lt,xi,(op_window w hi hx xx ae xi ⟨k,hk,mk⟩).mpr clear⟩

#print axioms op_repeat
#print axioms OPSeparate
#print axioms op_window
#print axioms op_windows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
