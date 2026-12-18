import RHCancelReturn
import RHStepCommon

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


/-- The only use of point recognition in the forward argument is
    to exclude a blank self-comparison at a unit contact. -/
theorem cancel_diagonal (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) : ∀ x, Q x e → ¬ sx_quiet Q x x := by
  intro v ve silent
  have vv := (spin_quiet sym).mp silent
  have ov := (point v o).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),fun i vi =>
    ⟨fun q => (zero i q).elim,fun q => (vv i vi q).elim⟩⟩
  exact zero e ((ov e).mpr ve)

/-- A silent diagonal admits a literal blank as its raw value. -/
theorem cancel_raw (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) : ∀ x, Q x e → ¬ sx_quiet Q x x := by
  intro x xe xx
  refine diag x o xe ?_ zero
  refine ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),?_,.inl zero⟩
  intro H G p i j xi _
  have a := frame_direction.mpr ((repeat_paired.mp p).1.aligned xi)
  exact ⟨fun ix => ((spin_quiet sym).mp xx i a (sym _ _ ix)).elim,
    fun jo => (zero j (sym _ _ jo)).elim⟩

theorem cancel_blank (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) : ∃ o, Origin Q o := by
  obtain ⟨sym,loop,roots,_,ff,total,_,one,back⟩ := geo
  exact (cancel_start sym loop ff roots total one back).2

/-- Global blank reflection is a consequence of the recovered motion. -/
theorem cancel_global (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (ff : Q f f) (fe : sx_quiet Q f e)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  have turn : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (one x).imp (fun _ a => cancel_turn sym loop ff fe zero back a)
  have rot := (spin_canonical sym loop run ff fe eq turn).1
  exact fun x => ⟨one x,fun _ xu => (rot.1.origin
    (cancel_turn sym loop ff fe zero back xu)).mpr⟩

/-- Recover each of the old input tests at the very same marks. -/
theorem cancel_expand (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (column : ∀ x, Q x e → ¬ sx_quiet Q x x) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨sym,loop,roots,f,ff,total,ax,one,back⟩ := geo
  obtain ⟨run,o,zero⟩ := cancel_start sym loop ff roots total one back
  obtain ⟨fe,_,_,rows,eq⟩ := cancel_recover sym loop ff total ax one back run zero column
  have flow := cancel_global sym loop run zero ff fe one back eq
  exact ⟨sym,loop,roots,f,ff,rows,(step_restrict eq).2,flow⟩

/-- Restricting the old tests uses no point law. -/
theorem cancel_restrict (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := geo
  have eq := (step_restore sym loop ff roots rows ax ((blank_flow sym).mpr flow)).2
  refine ⟨sym,loop,roots,f,ff,step_total rows,?_,fun x => (flow x).1,
    fun x u _ => (flow x).2 u⟩
  intro k x a u v _ _ h xu av
  exact ((lift_equality.mp eq).2 k x a u v xu av).mp h

theorem cancel_from_box (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  obtain ⟨_,zero⟩ := cancel_blank geo
  exact cancel_expand geo (cancel_diagonal geo.1 zero point)

#print axioms cancel_diagonal
#print axioms cancel_raw
#print axioms cancel_blank
#print axioms cancel_global
#print axioms cancel_expand
#print axioms cancel_restrict
#print axioms cancel_from_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
