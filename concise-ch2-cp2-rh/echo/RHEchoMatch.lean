import RHEchoAxes
import RHNormalizeAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A paired test that keeps one contact in its first slot
    fixes every row. The fixed point need not be a unit. -/
theorem echo_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (r : Contact.Paired Q H G) (xi : H x i) (yj : H y j)
    (xt : Q x t) (it : Q i t) : Contact.Row Q y j := by
  have q := repeat_paired.mp r
  have m : Transmits Q H G :=
    ⟨r.1.1,r.2.1.1,fun h => ⟨fun k => (r.1.2.2 h k).mp,(sc_origin q h).mp⟩,
      fun h => ⟨fun k => (r.2.1.2.2 h k).mp,(sc_origin (sc_swap sym q) h).mp⟩,
      fun h g => (r.2.2 h g).mp⟩
  have row := ge_touch (q.1.aligned xi) xt it
  exact inward_fixed sym (b:=x) (fun u => ⟨u,echo_cover sym p xt u⟩) m xi row yj

theorem echo_hits (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (xt : Q x t) (ys : Q y s) : Contact.Match Q x t y s := by
  intro H G r i j xi yj
  exact ⟨fun it => (echo_pin sym p r xi yj xt it s).mp ys,
    fun js => (echo_pin sym p r yj xi ys js t).mp xt⟩

theorem echo_run (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    Contact.Reproduce Q e :=
  (lift_square sym ee (fun all => fe e (local_incidence (all f)) ee)).mpr
    (incidence_roots (normalize_axis sym p ee))

#print axioms echo_pin
#print axioms echo_hits
#print axioms echo_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
