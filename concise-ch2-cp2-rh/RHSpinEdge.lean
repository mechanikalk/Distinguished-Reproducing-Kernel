import RHSpinAxes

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


/-- Each test in the second direction is blank or reached by a
    paired change. No square or transitivity test at f is supplied. -/
theorem spin_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft
  obtain ⟨u,tu⟩ := one t
  rcases spin_visible sym loop run eq ff fe tu with miss|⟨_,_,i,p,h,hit⟩
  · have et := (spin_axis sym loop run eq fe).mp miss
    rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
    · exact .inl z
    have af := (p.1.2.2 h f).mpr (frame_direction.mp ft)
    exact ((spin_quiet sym).mp fe e (frame_direction.mpr af) loop).elim
  have fi := (p.1.2.2 h f).mp (frame_direction.mp ft)
  have row := ge_touch (total_aligned_flip fi) hit ff
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact .inr ⟨_,_,rb_shift_back q,sat _ _ _ h row⟩

/-- The second mark for the next test is supplied by evaluation of e.
    No initial rule assigns it a partner. -/
theorem spin_next (loop : Q e e)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∃ j, TurnAt Q f e e j ∧ Q j j ∧
      ∀ x, ∃ u, TurnAt Q f e x u ∧ Contact.Match Q u j e x := by
  obtain ⟨j,ej,more⟩ := total e
  refine ⟨j,ej,(more j ej Eq Eq (repeat_paired.mpr (sc_refl Q)) j e rfl rfl).mpr loop,?_⟩
  intro x
  obtain ⟨u,xu,all⟩ := total x
  exact ⟨u,xu,all j ej⟩

/-- At f the answering row is exactly the row of the unit. -/
theorem spin_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (fu : TurnAt Q f e f u) : Contact.Row Q u e := by
  have ue := (spin_mark sym ff loop fe fu).mp ff
  have quiet : Same Q f u e := fun t ft =>
    ⟨fun h => (fu.1 t ft h).elim,fun h => (fe t ft h).elim⟩
  exact lift_two_axes eq u e ((frame_directional sym).mpr (rb_shift_meet sym ue loop))
    ((frame_directional sym).mpr quiet)

#print axioms spin_reach
#print axioms spin_next
#print axioms spin_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
