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

/-- If r is fixed by the adjoint, rotating r in opposite senses
    gives an adjoint pair with zero sum and product r squared. -/
theorem axis_rotate_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j)
    (fixed : am_star Q e o r r) (sq : am_mul Q e o r r u) :
    ∃ x y, am_star Q e o x y ∧ AxisSum Q f o y x o ∧ am_mul Q e o x y u := by
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  have er := ((early_star_iff sym loop run zero off).mp fixed).1
  obtain ⟨D,i,j,_,p,ei,_,je,_,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  obtain ⟨x,rx⟩ := p.1.1 r
  obtain ⟨y,yr⟩ := p.1.2.1 r
  have ix := am_of (o := o) p ei rx
  have ri := early_mul_comm sym loop run zero off comm er ix
  have rj := early_mul_comm sym loop run zero off comm er (am_of (rb_shift_back p) je yr)
  have ro : am_mul Q e o r o o := early_mul_comm sym loop run zero off comm er am_zero_left
  have sum := axis_sum_distrib sym loop run zero off ij ri rj ro
  have product := early_compose sym loop run zero off ri (am_of p ei yr) sq
  have ey := (p.1.2.2 yr e).mpr (frame_direction.mp er)
  refine ⟨x,y,?_,axis_sum_comm sym loop zero rot fe run cover both slide oe sum ey,product⟩
  have ex := early_product_axis sym loop run zero off ix er
  obtain ⟨z,xz,_,_⟩ := raw_involution sym loop run ex
  have star : am_star Q e o i j := .inr ⟨D,D,pmv_of p,ei,je⟩
  have rz := early_star_product sym loop run zero off ix star fixed
    ((early_star_iff sym loop run zero off).mpr ⟨ex,xz⟩)
  have zy := early_single sym loop run zero off rz rj
  exact (early_star_iff sym loop run zero off).mpr ⟨ex,early_rename sym loop run xz zy⟩

/-- A cancellation inside two consecutive sums leaves the
    starting value unchanged. -/
theorem axis_sum_undo (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (yx : AxisSum Q f o y x o) (xu : AxisSum Q f o x u v) : AxisSum Q f o y v u := by
  obtain ⟨_,m,oy,xo⟩ := yx
  obtain ⟨t,vt⟩ := m.toParallel.total v
  have yv : AxisSum Q f o y v t := ⟨_,m,oy,vt⟩
  have tu := axis_sum_assoc sym loop zero rot fe run cover both ⟨_,m,oy,xo⟩ xu yv
    (axis_sum_left o f u)
  exact axis_sum_move sym yv am_refl am_refl tu

#print axioms axis_rotate_pair
#print axioms axis_sum_undo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
