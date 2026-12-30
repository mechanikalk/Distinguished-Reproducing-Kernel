import RHEarlyAddFixed
import RHEarlyPeriod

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


/-- Every product with its adjoint is a square of a fixed scalar.
    Take the backward crossing of the original paired motion. -/
theorem early_norm_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ i, am_star Q e o i i ∧ am_mul Q e o i i u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases bd with ⟨bo,do'⟩|⟨H,G,r,eb,de⟩
  · exact ⟨o,am_star_zero,early_mul_move sym loop run zero off mul bo do' am_refl⟩
  have p := early_reflect sym loop run zero off r
  have closed := repeat_closure sym loop run
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨A,_,m,_,_,sq⟩ := hs_cross_squares sym comm
    (fun h => hs_closure_axes zero sym closed h) (fun h => off (fun t => frame_direction.mpr (h t)))
    closed (fun z => z e loop) p
  obtain ⟨j,jb⟩ := p.2.1.2.1 b
  have dj := am_of (o := o) (rb_shift_back (sc_swap sym p)) de jb
  have db := early_mul_comm sym loop run zero off comm
    (frame_direction.mpr ((p.2.1.2.2 de e).mpr am_unit)) mul
  have ju := early_single sym loop run zero off dj db
  obtain ⟨i,ei⟩ := m.1.1 e
  obtain ⟨v,iv⟩ := m.1.1 i
  exact ⟨i,.inr ⟨_,_,pmv_of m,ei,ei⟩,early_mul_move sym loop run zero off (am_of m ei iv)
    am_refl am_refl (am_trans (sq e b j eb jb i v ei iv) ju)⟩

/-- A live order distinction and the exclusion of a self-cancelling
    unit rule out cancellation of the unit by a norm. -/
theorem early_norm_live (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (ne : ¬ AxisSum Q f o e e o) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) : ¬ Origin Q a := by
  intro za
  have ao : SameRow Q a o := fun t => ⟨fun h => (za t h).elim,fun h => (zero t h).elim⟩
  have neg := axis_sum_move sym sum am_refl am_refl ao
  obtain ⟨i,fix,sq⟩ := early_norm_square sym loop zero rot fe run slide oe bd mul
  exact axis_no_fixed_root sym loop zero rot fe run cover both slide oe phase ne neg sq fix

#print axioms early_norm_square
#print axioms early_norm_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
