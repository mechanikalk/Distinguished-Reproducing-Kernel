import RHPolarSelection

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

/-- The addition graph used in polar_select. -/
def cr_add (Q : X → X → Prop) (a x y : X) : Prop :=
  ∃ o, Origin Q o ∧ ActiveLink Q o a x y

/-- The multiplier acts on an arbitrary input row. -/
def cr_mul (Q : X → X → Prop) (e a x y : X) : Prop :=
  (Origin Q a ∧ Origin Q y) ∨
    ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)

/-- The entire ternary relation S of polar_select, before a cell reading. -/
def cr_graph (Q : X → X → Prop) (e z b a : X) : Prop :=
  ∃ c d r, cr_add Q e z c ∧ cr_mul Q e c c d ∧ cr_mul Q e c d r ∧ cr_mul Q e r b a

theorem cr_add_iff (sol : rax_solution Q e K L) (ee : Q e e) (a x y : X) :
    cr_add Q a x y ↔ IntrinsicSum Q a x y := by
  have old := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,sol⟩).2
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  constructor
  · rintro ⟨p,zp,h⟩
    exact (recenter_sum sol ee p a x y zp).mp ((link p a x y).mp h)
  intro h
  obtain ⟨p,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have zp := ra_origin w
  exact ⟨p,zp,(link p a x y).mpr ((recenter_sum sol ee p a x y zp).mpr h)⟩

theorem cr_mul_iff (sol : rax_solution Q e K L) (ee : Q e e)
    (w : rw_marked Q e o f M D P) (a x y : X) :
    cr_mul Q e a x y ↔ am_mul Q e o a x y := by
  apply Iff.symm
  apply (contact_multiply (contact_directions sol ee) (ra_origin w) a x y).trans
  exact or_congr Iff.rfl (views_multiply w.1)

#print axioms cr_add
#print axioms cr_mul
#print axioms cr_graph
#print axioms cr_add_iff
#print axioms cr_mul_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
