import RHStepReflect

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


/-- Recover the full two-sided unit law for the original marks e,f. -/
theorem step_restore (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    sx_quiet Q f e ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) := by
  obtain ⟨run,o,zero⟩ := step_start sym loop roots (step_total rows) share
  have fe := step_marks sym loop run zero rows ax ff share
  have vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
    intro x
    obtain ⟨u,xu⟩ := blank_total share x
    exact step_visible sym loop run rows ff fe ((blank_test sym loop ff fe zero share x u).mp xu)
  have m := step_forward sym rows ax
  have proxy := step_proxy sym loop run zero rows fe vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym loop run rows fe m proxy
  refine ⟨fe,lift_equality.mpr ⟨m.1,?_⟩⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym loop run rows ff fe vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

/-- The reduction applies even before requiring point recognition. -/
theorem step_equivalence :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,eq,flow⟩
    obtain ⟨rows,ax⟩ := step_restrict eq
    exact ⟨sym,loop,roots,f,ff,rows,ax,flow⟩
  rintro ⟨sym,loop,roots,f,ff,rows,ax,flow⟩
  have eq := (step_restore sym loop ff roots rows ax ((blank_flow sym).mpr flow)).2
  exact ⟨sym,loop,roots,f,ff,eq,flow⟩

/-- The diagonal of the common-output test gives availability. -/
theorem step_diagonal (recognize : ∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    ∀ x, ∃ u, LocalStep Q e f x u :=
  fun x => ((recognize x x).mp ⟨.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl⟩).imp
    (fun _ h => h.1)

/-- A common output is symmetric. At a blank this exchanges the
    two orders of (5), which recovers recognition of every point. -/
theorem step_recognize (zero : Origin Q o) (recognize : ∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) := by
  have point := blank_recognize (R:=LocalStep Q e f) zero
    (fun k h => (recognize o k).mp ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),h⟩)
    (fun k h => ((recognize k o).mpr h).2)
  exact ⟨point,fun x y => (point y x).trans (recognize x y)⟩

/-- No full comparison law or separate point test occurs on the right. -/
theorem step_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, (Contact.A Q y x ∧ Contact.Agree Q y x y) ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x := by
  constructor
  · intro sol
    have point := self_point (contact_direction_iff.mpr sol)
    obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := step_equivalence.mp (blank_column.mp sol).1
    exact ⟨sym,loop,roots,f,ff,fun x y => (point y x).symm.trans (rows x y),ax,flow⟩
  rintro ⟨sym,loop,roots,f,ff,recognize,ax,flow⟩
  have share := (blank_flow sym).mpr flow
  obtain ⟨_,o,zero⟩ := step_start sym loop roots (step_diagonal recognize) share
  obtain ⟨point,rows⟩ := step_recognize zero recognize
  have geo := step_equivalence.mpr ⟨sym,loop,roots,f,ff,rows,ax,flow⟩
  exact blank_column.mpr ⟨geo,o,zero,fun k _ => (blank_switch zero).mp point k⟩

#print axioms step_restore
#print axioms step_equivalence
#print axioms step_diagonal
#print axioms step_recognize
#print axioms step_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
