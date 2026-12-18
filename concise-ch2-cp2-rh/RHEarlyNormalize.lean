import RHEarlyNormalizePair
import RHEarlyNorm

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

/-- For an adjoint pair x and y with y + x = 0, distributing twice
    gives (1 + x)(1 + y) = 1 + xy. -/
theorem axis_shift_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (star : am_star Q e o x y) (cancel : AxisSum Q f o y x o)
    (xy : am_mul Q e o x y u) (sum : AxisSum Q f o e u a) :
    ∃ j k, am_star Q e o j k ∧ am_mul Q e o j k a := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨ex,read⟩ := (early_star_iff sym loop run zero off).mp star
  obtain ⟨j,ej⟩ := axis_sum_total sym loop zero run slide oe am_unit x
  obtain ⟨k,ek⟩ := axis_sum_total sym loop zero run slide oe am_unit y
  have je := axis_sum_closed sym loop zero rot fe run cover ej (frame_direction.mp ex)
  have ke := axis_sum_closed sym loop zero rot fe run cover ek (frame_direction.mp read.1)
  have kdir := frame_direction.mpr ke
  have ee : RawRead Q e e e e :=
    raw_of_match sym loop run (.inl (fun _ => Iff.rfl)) raw_self
  have jk := early_conj_add sym loop zero rot fe slide oe run cover both
    (frame_direction.mp ex) ee read ej ek
  refine ⟨j,k,(early_star_iff sym loop run zero off).mpr ⟨frame_direction.mpr je,jk⟩,?_⟩
  obtain ⟨v,xk⟩ := early_total sym loop run zero ex k
  have xe := early_mul_comm sym loop run zero off comm ex am_one_left
  have xu := axis_sum_distrib sym loop run zero off ek xe xy xk
  have yv := axis_sum_undo sym loop zero rot fe run cover both cancel xu
  have kv := axis_sum_join sym loop zero rot fe run cover both ek yv sum
  obtain ⟨z,kj⟩ := early_total sym loop run zero kdir j
  have unit := early_mul_comm sym loop run zero off comm kdir am_one_left
  have kx := early_mul_comm sym loop run zero off comm kdir xk
  have kz := axis_sum_distrib sym loop run zero off ej unit kx kj
  have za := axis_sum_single sym loop zero rot fe run cover both kz kv
  exact early_mul_comm sym loop run zero off comm (frame_direction.mpr je)
    (early_mul_move sym loop run zero off kj am_refl am_refl za)

/-- The length needed to normalize a point contacting the unit
    exists. It is constructed from a fixed root of the norm of b
    and a skew root of minus one. -/
theorem axis_one_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) :
    ∃ j k, am_star Q e o j k ∧ am_mul Q e o j k a := by
  obtain ⟨r,fixed,sq⟩ := early_norm_square sym loop zero rot fe run slide oe bd mul
  obtain ⟨x,y,star,cancel,xy⟩ := axis_rotate_pair sym loop zero rot fe run cover both
    slide oe phase fixed sq
  exact axis_shift_norm sym loop zero rot fe run cover both slide oe star cancel xy sum

#print axioms axis_shift_norm
#print axioms axis_one_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
