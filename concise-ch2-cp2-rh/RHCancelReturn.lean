import RHCancelInverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Local readings suffice for the forward law. -/
theorem cancel_local (sym : ∀ x y, Q x y → Q y x)
    (ax : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v := by
  intro k x a u v ke ea xu av h
  exact (frame_directional sym).mp (ax k x a u v ke ea ((frame_directional sym).mpr h) xu av)

/-- The shared-answer criterion now follows from the computed left inverse. -/
theorem cancel_alias (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (one : ∀ x, ∃ y, N x y) (left : ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) :
    ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u := by
  intro x y
  constructor
  · intro row
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,step_input (fun t _ => row t) (fun t _ => row t) xu⟩
  rintro ⟨u,xu,yu⟩
  obtain ⟨z,uz⟩ := one u
  exact fun t => (left x u z xu uz t).trans (left y u z yu uz t).symm

/-- Derive separation, the left inverse and the complete two-way
    comparison rule, before constructing a turn, coordinates or a kernel. -/
theorem cancel_recover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ax : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) :
    sx_quiet Q f e ∧ (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ N, StepForward Q e f N ∧ N e o ∧
      ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z) ∧ (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) := by
  have small : (∀ x, ∃ u, LocalStep Q e f x u) ∧
      ∀ {k x a u v}, Q k e → Contact.A Q e a → LocalStep Q e f x u →
        LocalStep Q e f a v → Same Q k x a → Same Q k u v := ⟨total,cancel_local sym ax⟩
  have fe := cancel_marks sym loop run zero small ff one back column
  have vis := cancel_visible sym loop run zero total ff fe one back
  obtain ⟨n,en,_,no⟩ := cancel_predecessor sym loop zero total ff fe vis one
  have hidden : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x :=
    fun _ => cancel_hidden sym loop run zero small en no
  have trans := cancel_transverse sym loop run zero small ff fe vis one hidden
  have peak := cancel_peak sym loop run zero small fe trans
  have m := cancel_forward sym total (fun k x a u v ke fa =>
    ax k x a u v ke (cancel_direction sym loop run total hidden peak fa))
  have both := cancel_rank sym loop run zero peak m ff fe vis trans
  obtain ⟨N,g,eo,left⟩ := cancel_left sym loop run zero m fe both en no
  have rows := cancel_alias total g.1 left
  have proxy := step_proxy sym loop run zero rows fe vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym loop run rows fe m proxy
  refine ⟨fe,both,⟨N,g,eo,left⟩,rows,lift_equality.mpr ⟨m.1,?_⟩⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym loop run rows ff fe vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

#print axioms cancel_local
#print axioms cancel_alias
#print axioms cancel_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
