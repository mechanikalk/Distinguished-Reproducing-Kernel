import RHEarlyAddSkew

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

theorem axis_fixed_row (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (aa : RawRead Q e a e a)
    (ab : SameRow Q a b) (bc : RawRead Q e b e c) : SameRow Q a c := by
  have m : Contact.Match Q b e a e :=
    fun _ _ p _ _ bi aj => rw_pair_congr (repeat_paired.mp p) bi aj (am_rev ab) e
  exact raw_unique sym loop run (raw_of_match sym loop run aa.1 (raw_chain m aa.2.1)) bc

/-- Both square roots of minus one are exchanged by reversal.
    If either is fixed, the unit must be its own negative. -/
theorem axis_no_fixed_root (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (en : AxisSum Q f o e n o)
    (ii : am_mul Q e o i i n) : ¬ am_star Q e o i i := by
  intro fixed
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨ei,ri⟩ := (early_star_iff sym loop run zero off).mp fixed
  obtain ⟨D,a,b,t,p,ea,step,be,et,ab⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  have nt := axis_sum_cancel_left sym loop zero rot fe run cover both en et am_refl
  have sq := early_mul_move sym loop run zero off ii am_refl am_refl nt
  have ra := early_adjoint sym loop run p ea be
  have rb := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) be ea
  have ae := (p.1.2.2 ea e).mp am_unit
  have row : SameRow Q a b := by
    rcases axis_two_roots sym loop zero rot fe run cover both slide oe ae
      (frame_direction.mp ei) (am_of p ea step) sq with ai|inv
    · have ib := axis_fixed_row sym loop run ri (am_rev ai) ra
      exact am_trans ai ib
    have ib := axis_sum_cancel_left sym loop zero rot fe run cover both inv ab am_refl
    have ia := axis_fixed_row sym loop run ri ib rb
    exact am_trans (am_rev ia) ib
  have te := rw_pair_congr p step be row
  exact ne (axis_sum_move sym et am_refl te am_refl)

#print axioms axis_fixed_row
#print axioms axis_no_fixed_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
