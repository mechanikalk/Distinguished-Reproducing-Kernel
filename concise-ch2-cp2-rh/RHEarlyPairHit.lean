import RHEarlyPairMove
import RHEarlyAddChart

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


/-- At a contact of the unit, add the two representatives and
    compare with the sum of the original arguments. Agreement in
    that direction suffices. -/
theorem early_pair_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  have ya := (early_contact_read sym loop zero rot fe whole cover xe r.1).mp r
  have zb := (early_contact_read sym loop zero rot fe whole cover xe s.1).mp s
  obtain ⟨_,p,yz⟩ := sum
  obtain ⟨v,ab⟩ := p.total a b
  have tv := p.compatible (fun q => q e xe) ya zb yz ab
  have vu := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ab (frame_direction.mp r.1)) add
  have eu := axis_sum_closed sym loop zero rot fe run cover add (frame_direction.mp s.1)
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr eu)).mpr
    (fun i xi => (tv i xi).trans (vu i))

/-- Normalize the first slot to a unit contact, add there and
    undo the paired change on the result. -/
theorem early_pair_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (comm : hs_pair_order Q) (h : sc_pair Q H G) (xv : H x v) (ve : Q v e)
    (r : RawRead Q e x y a) (s : RawRead Q e x z b)
    (sum : IntrinsicSum Q y z t) (add : AxisSum Q f o a b u) : RawRead Q e x t u := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨i,ia⟩ := h.2.1.2.1 a
  obtain ⟨j,jb⟩ := h.2.1.2.1 b
  obtain ⟨k,ku⟩ := h.2.1.2.1 u
  have ij := axis_sum_pair sym zero (rb_shift_back (sc_swap sym h)) add ia jb ku
  have first := early_pair_first sym loop run comm h xv ia r
  have second := early_pair_first sym loop run comm h xv jb s
  have read := early_pair_unit sym loop zero rot fe whole cover both ve first second sum ij
  exact early_pair_first sym loop run comm (rb_shift_back h) xv ku read

/-- The reading of a blank first input is blank at every point. -/
theorem early_pair_zero (zero : Origin Q x)
    (r : RawRead Q e x y a) : Origin Q a := by
  rcases r.2.2 with z|⟨_,_,i,p,h,q⟩
  · exact z
  exact ((sc_origin (repeat_paired.mp p) h).mp zero y q).elim

#print axioms early_pair_unit
#print axioms early_pair_hit
#print axioms early_pair_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
