import FplCubicNotation

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {K L : X → X → X → Prop}

/-- A parameter occurs in the first slot. -/
def cr_axis (S : X → X → X → Prop) (z : X) : Prop :=
  ∃ b a, S z b a

/-- Every represented parameter fixes this point. -/
def cr_blank (S : X → X → X → Prop) (t : X) : Prop :=
  ∀ z, cr_axis S z → S z t t

/-- These tests use only the ternary graph. The last one also uses the mark. -/
def cr_readings (Q : X → X → Prop) (e : X) : Prop :=
  let S := cr_graph Q e
  (∀ z, cr_axis S z ↔ Contact.A Q e z) ∧
  (∀ t, cr_blank S t ↔ Origin Q t) ∧
  (∀ t, cr_blank S t → ∀ x y, S t x y ↔ SameRow Q x y) ∧
  (∀ t, cr_blank S t → ∀ n, S n e t ↔ IntrinsicSum Q e n t)

/-- The action formula applies to every second input, including transverse points. -/
theorem cr_read_action (sol : rax_solution Q e K L) (ee : Q e e)
    (w : rw_marked Q e o f M D P) (z b a : X) :
    cr_graph Q e z b a ↔ ∃ r, ac_shift Q e o z r ∧ am_mul Q e o r b a := by
  have prod := cr_mul_iff sol ee w
  constructor
  · rintro ⟨c,d,r,s,p,q,m⟩
    exact ⟨r,⟨c,d,(cr_add_iff sol ee e z c).mp s,(prod c c d).mp p,(prod c d r).mp q⟩,
      (prod r b a).mp m⟩
  rintro ⟨r,⟨c,d,s,p,q⟩,m⟩
  exact ⟨c,d,r,(cr_add_iff sol ee e z c).mpr s,(prod c c d).mpr p,
    (prod c d r).mpr q,(prod r b a).mpr m⟩

theorem cr_read_axis (sol : rax_solution Q e K L) (ee : Q e e) (z : X) :
    cr_axis (cr_graph Q e) z ↔ Contact.A Q e z := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  constructor
  · rintro ⟨b,a,h⟩
    obtain ⟨_,⟨_,_,s,p,_⟩,_⟩ := (cr_read_action sol ee w z b a).mp h
    exact frame_direction.mpr (az_diff_axis w am_unit (ad_axis w p) s)
  intro axis
  obtain ⟨r,h,ra⟩ := ac_shift_total w (frame_direction.mp axis)
  exact ⟨e,r,(cr_read_action sol ee w z e r).mpr ⟨r,h,am_one_right w ra⟩⟩

/-- The additive inverse of the mark supplies a parameter acting by zero. -/
theorem cr_read_blank (sol : rax_solution Q e K L) (ee : Q e e) (t : X) :
    cr_blank (cr_graph Q e) t ↔ Origin Q t := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have act := cr_read_action sol ee w
  constructor
  · intro h
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have param := (cr_read_axis sol ee n).mpr (frame_direction.mpr (an_axis w en).1)
    obtain ⟨r,shift,m⟩ := (act n t t).mp (h n param)
    exact (am_is_zero w).mpr ((am_zero w m).mpr (.inl ((ac_shift_zero w shift).mpr en)))
  rintro blank z ⟨b,a,h⟩
  obtain ⟨r,shift,m⟩ := (act z b a).mp h
  have ot := am_rev ((am_is_zero w).mp blank)
  exact (act z t t).mpr ⟨r,shift,am_move w (am_zero_right w (ad_axis w m)) am_refl ot ot⟩

/-- At any common fixed point the graph gives the row equivalence on all names.
    Reversing the roles of the parameter and the fixed point detects minus one. -/
theorem cr_read (sol : rax_solution Q e K L) (ee : Q e e) : cr_readings Q e := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have act := cr_read_action sol ee w
  refine ⟨cr_read_axis sol ee,cr_read_blank sol ee,?_,?_⟩
  · intro t blank x y
    have zt := (cr_read_blank sol ee t).mp blank
    have one : ac_shift Q e o t e :=
      ⟨e,e,((an_group w).reversible.toProbeSum.zero zt e).2,am_one_left,am_one_left⟩
    constructor
    · intro h
      obtain ⟨r,shift,m⟩ := (act t x y).mp h
      exact am_congr w am_one_left m (ac_shift_unique w one shift am_refl) am_refl
    intro xy
    exact (act t x y).mpr ⟨e,one,am_move w am_one_left am_refl am_refl xy⟩
  intro t blank n
  have tz := (am_is_zero w).mp ((cr_read_blank sol ee t).mp blank)
  constructor
  · intro h
    obtain ⟨r,shift,m⟩ := (act n e t).mp h
    have rz := ((am_zero w m).mp tz).resolve_right (am_one_live w)
    exact (ag_rows w am_refl am_refl tz).mpr ((ac_shift_zero w shift).mp rz)
  intro en
  have no : IntrinsicSum Q e n o := (ag_rows w am_refl am_refl tz).mp en
  exact (act n e t).mpr ⟨o,⟨o,o,no,am_zero_left,am_zero_left⟩,.inl ⟨am_refl,tz⟩⟩

#print axioms cr_axis
#print axioms cr_blank
#print axioms cr_readings
#print axioms cr_read_action
#print axioms cr_read_axis
#print axioms cr_read_blank
#print axioms cr_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
