import RHSpinCanonical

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


/-- Convert the earlier conditions to comparisons, even for a table
    that fails to make contact along some of its own directions. -/
theorem spin_required (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u := by
  obtain ⟨sym,loop,roots,_,f,rot,fe,eq⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact ⟨sym,loop,roots,f,(rot.1.edge fe fe).mpr loop,
    fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et),
    eq,spin_trials sym loop run rot fe eq⟩

/-- Recover all the properties of the turn at the same marks without
    using the condition on the unit column. -/
theorem spin_reproduction (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u) :
    ∃ f, hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e ∧
    (∀ x, ∃ y z u, TurnAt Q f e x y ∧ TurnAt Q f e y z ∧
      TurnAt Q f e z u ∧ TurnAt Q f e u x) ∧
    (∀ x y u v, TurnAt Q f e x u → TurnAt Q f e y v → Contact.Match Q u v y x) := by
  obtain ⟨sym,loop,roots,f,ff,fe,eq,one⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨rot,across⟩ := spin_canonical sym loop run ff fe eq one
  exact ⟨f,rot,across,spin_every sym loop run ff fe eq one,
    spin_law sym loop run ff fe eq one⟩

/-- At a self-contacting mark these tests are necessary and sufficient
    for a kernel pair. No motion or chosen inverse is supplied. -/
theorem spin_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u := by
  refine ⟨?_,fun h => contact_direction_iff.mp (spin_forward h)⟩
  intro sol
  obtain ⟨sym,loop,col,rest⟩ := lift_criterion.mp sol
  exact ⟨sym,loop,col,(spin_required ⟨sym,loop,rest⟩).2.2⟩

#print axioms spin_required
#print axioms spin_reproduction
#print axioms spin_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
