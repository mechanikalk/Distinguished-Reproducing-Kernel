import RHEarlyAddComm
import RHEarlyAction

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

/-- Every recovered scalar preserves addition along the axis.
    No slide or frame is needed beyond the one witnessing the sum. -/
theorem axis_sum_distrib (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (s : AxisSum Q f o a x u) (ka : am_mul Q e o k a b)
    (kx : am_mul Q e o k x y) (ku : am_mul Q e o k u v) :
    AxisSum Q f o b y v := by
  rcases (early_action sym loop run zero off).mp ka with ⟨zk,_⟩|⟨_,_,p,ek,ab⟩
  · have row {r w} (h : am_mul Q e o k r w) : SameRow Q o w :=
      early_single sym loop run zero off
        ((early_action sym loop run zero off).mpr (.inl ⟨zk,zero⟩)) h
    exact axis_sum_move sym (axis_sum_left o f o) (row ka) (row kx) (row ku)
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,ud⟩ := p.1.1 u
  have cy := early_single sym loop run zero off (am_of p ek xc) kx
  have dv := early_single sym loop run zero off (am_of p ek ud) ku
  exact axis_sum_move sym (axis_sum_pair sym zero p s ab xc ud) am_refl cy dv

/-- Given the displacement and the result, the input always exists.
    This also supplies subtraction of axial values. -/
theorem axis_sum_solve (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (u : X) : ∃ x, AxisSum Q f o a x u := by
  obtain ⟨_,_,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  obtain ⟨x,xu⟩ := m.toParallel.onto u
  exact ⟨x,_,m,oa,xu⟩

theorem axis_sum_subtract (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eu : Aligned Q e u) :
    ∃ x, Aligned Q e x ∧ AxisSum Q f o a x u := by
  obtain ⟨x,ax⟩ := axis_sum_solve sym loop zero run slide oe ea u
  obtain ⟨_,_,_,du⟩ := axis_sum_reverse ax
  exact ⟨x,axis_sum_closed sym loop zero rot fe run cover du eu,ax⟩

theorem axis_sum_cancel_left (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ax : AxisSum Q f o a x u) (ay : AxisSum Q f o a y v) (uv : SameRow Q u v) :
    SameRow Q x y := by
  obtain ⟨_,m,oa,xu⟩ := ax
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have vz := axis_sum_single sym loop zero rot fe run cover both ay ⟨_,m,oa,yz⟩
  exact pmx_row sym (pmx_of (parallel_reverse m.toParallel)) xu yz (am_trans uv vz)

#print axioms axis_sum_distrib
#print axioms axis_sum_solve
#print axioms axis_sum_subtract
#print axioms axis_sum_cancel_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
