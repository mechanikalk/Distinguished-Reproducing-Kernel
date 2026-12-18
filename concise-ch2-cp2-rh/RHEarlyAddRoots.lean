import RHEarlyAddDistribute
import RHEarlyTimes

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

theorem axis_sum_right (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (run : Contact.Reproduce Q e) (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) : AxisSum Q f o a o a := by
  obtain ⟨_,_,m,ma,_⟩ := axis_sum_total sym loop zero run slide oe ea o
  exact ⟨_,m,ma,ma⟩

/-- Equality on axial rows can be tested by subtracting one from
    the other. A live difference comes with an actual paired change. -/
theorem axis_row_decide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eb : Aligned Q e b) : SameRow Q a b ∨ ¬ SameRow Q a b := by
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  have bo := axis_sum_right sym loop zero run slide oe eb
  rcases contact_reach sym loop run ed with blank|⟨_,_,p,h⟩
  · have row : SameRow Q d o := fun t => ⟨fun k => (blank t k).elim,fun k => (zero t k).elim⟩
    exact .inl (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) bo)
  right
  intro same
  have row := axis_sum_cancel_left sym loop zero rot fe run cover both bd bo same
  exact (sc_origin p h).mpr (fun t k => zero t ((row t).mp k)) e loop

/-- If two axial values have equal squares, their difference kills
    their sum. Every live difference acts by a reversible motion. -/
theorem axis_two_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ea : Aligned Q e a) (eb : Aligned Q e b) (aa : am_mul Q e o a a z)
    (bb : am_mul Q e o b b z) : SameRow Q a b ∨ AxisSum Q f o a b o := by
  obtain ⟨d,ed,bd⟩ := axis_sum_subtract sym loop zero rot fe run cover slide oe eb ea
  rcases contact_reach sym loop run ed with blank|⟨_,_,p,h⟩
  · have row : SameRow Q d o := fun t => ⟨fun k => (blank t k).elim,fun k => (zero t k).elim⟩
    exact .inl (axis_sum_single sym loop zero rot fe run cover both
      (axis_sum_move sym bd am_refl row am_refl) (axis_sum_right sym loop zero run slide oe eb))
  right
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have ae := frame_direction.mpr ea
  have be := frame_direction.mpr eb
  obtain ⟨u,ab⟩ := early_total sym loop run zero ae b
  obtain ⟨v,da⟩ := p.1.1 a
  obtain ⟨w,db⟩ := p.1.1 b
  obtain ⟨t,sum⟩ := axis_sum_total sym loop zero run slide oe eb a
  obtain ⟨r,dt⟩ := p.1.1 t
  have uv := axis_sum_distrib sym loop run zero off bd ab
    (early_mul_comm sym loop run zero off comm ae (am_of p h da)) aa
  have zw := axis_sum_distrib sym loop run zero off bd bb
    (early_mul_comm sym loop run zero off comm be (am_of p h db))
    (early_mul_comm sym loop run zero off comm be ab)
  have wv := axis_sum_pair sym zero p sum db da dt
  have ez := axis_sum_axis zero cover zw
  obtain ⟨q,zr⟩ := axis_sum_total sym loop zero run slide oe ez r
  have qz := axis_sum_assoc sym loop zero rot fe run cover both zw wv zr uv
  have ro := axis_sum_cancel_left sym loop zero rot fe run cover both zr
    (axis_sum_right sym loop zero run slide oe ez) qz
  have zt := (sc_origin p dt).mpr (fun i k => zero i ((ro i).mp k))
  have row : SameRow Q t o := fun i => ⟨fun k => (zt i k).elim,fun k => (zero i k).elim⟩
  exact axis_sum_move sym (axis_sum_comm sym loop zero rot fe run cover both slide oe sum ea)
    am_refl am_refl row

#print axioms axis_sum_right
#print axioms axis_row_decide
#print axioms axis_two_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
