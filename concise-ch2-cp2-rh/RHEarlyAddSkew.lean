import RHEarlyAddRoots
import RHEarlyConjAdd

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

/-- Subtract the adjoint of a distinguished reading from the reading.
    Its difference is live and its adjoint is its additive inverse. -/
theorem axis_skew_difference (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ H G d u, sc_pair Q H G ∧ H e d ∧ G u e ∧ AxisSum Q f o d u o := by
  obtain ⟨_,_,a,b,p,h,k,diff⟩ := phase
  have ea := (p.1.2.2 h e).mp am_unit
  have eb := (p.2.1.2.2 k e).mpr am_unit
  have ab := early_adjoint sym loop run p h k
  have ba := early_adjoint sym loop run (rb_shift_back (sc_swap sym p)) k h
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  have live : ¬ Origin Q d := by
    intro zd
    have row : SameRow Q d o := fun t => ⟨fun r => (zd t r).elim,fun r => (zero t r).elim⟩
    exact diff (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  obtain ⟨H,G,q,hd⟩ := (contact_reach sym loop run ed).resolve_left live
  obtain ⟨u,ue⟩ := q.2.1.2.1 e
  obtain ⟨v,av⟩ := axis_sum_total sym loop zero run slide oe ea u
  have du := early_adjoint sym loop run q hd ue
  have av' := early_conj_add sym loop zero rot fe slide oe run cover both ed ba du bd av
  have vb := raw_unique sym loop run av' ab
  have db := axis_sum_comm sym loop zero rot fe run cover both slide oe bd ed
  obtain ⟨g,dg,_,ga⟩ := axis_sum_reverse db
  have ag := axis_sum_comm sym loop zero rot fe run cover both slide oe ga ea
  have ug := axis_sum_cancel_left sym loop zero rot fe run cover both av ag vb
  exact ⟨H,G,d,u,q,hd,ue,axis_sum_move sym dg am_refl (am_rev ug) am_refl⟩

/-- A crossed square on the live difference is a self-paired motion.
    Its square sends the unit to the negative unit, since applying
    the partner to the cancelling difference sends its adjoint to e. -/
theorem axis_skew_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ D i j n, sc_pair Q D D ∧ D e i ∧ D i n ∧ D j e ∧
      AxisSum Q f o e n o ∧ AxisSum Q f o i j o := by
  obtain ⟨H,G,d,u,p,hd,ue,du⟩ := axis_skew_difference sym loop zero rot fe run cover both
    slide oe phase
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have closed := repeat_closure sym loop run
  obtain ⟨_,D,_,q,sq,_⟩ := hs_cross_squares sym (early_order sym loop zero rot fe run slide oe)
    (fun h => hs_closure_axes zero sym closed h) off closed (fun z => z e loop) p
  obtain ⟨i,ei⟩ := q.1.1 e
  obtain ⟨n,step⟩ := q.1.1 i
  obtain ⟨j,je⟩ := q.1.2.1 e
  obtain ⟨b,db⟩ := p.2.1.1 d
  obtain ⟨z,oz⟩ := p.2.1.1 o
  have row {w} (zw : Origin Q w) : SameRow Q w o :=
    fun t => ⟨fun h => (zw t h).elim,fun h => (zero t h).elim⟩
  have g := sc_swap sym p
  have be := axis_sum_pair sym zero g du db ue oz
  have ne := axis_sum_move sym be (am_rev (sq e d b hd db i n ei step))
    am_refl (row ((sc_origin g oz).mp zero))
  have en := axis_sum_comm sym loop zero rot fe run cover both slide oe ne am_unit
  obtain ⟨s,so⟩ := q.1.2.1 o
  have ij := axis_sum_pair sym zero (rb_shift_back q) ne step je so
  exact ⟨D,i,j,n,q,ei,step,je,en,axis_sum_move sym ij am_refl am_refl
    (row ((sc_origin q so).mpr zero))⟩

theorem axis_skew_root (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ i j n, Aligned Q e i ∧ am_star Q e o i j ∧ am_mul Q e o i i n ∧
      AxisSum Q f o e n o ∧ AxisSum Q f o i j o := by
  obtain ⟨D,i,j,n,p,ei,step,je,en,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  exact ⟨i,j,n,(p.1.2.2 ei e).mp am_unit,.inr ⟨D,D,pmv_of p,ei,je⟩,am_of p ei step,en,ij⟩

#print axioms axis_skew_difference
#print axioms axis_skew_motion
#print axioms axis_skew_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
