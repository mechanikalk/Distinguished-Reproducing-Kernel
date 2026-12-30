import RHSpinCriterion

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


/-- At x=k, (4) and (5) are reflexive, so the common-output test
    alone supplies an answer at every point. -/
theorem spin_reflexive (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ x, ∃ u, TurnAt Q f e x u := by
  intro x
  obtain ⟨u,xu,_⟩ := h x x (.inl (fun _ => Iff.rfl)) (fun _ _ => Iff.rfl)
  exact ⟨u,xu⟩

/-- The input rows agree exactly when they have a common output.
    Totality supplies both names. Exact comparison and renaming put
    them on the same output name. -/
theorem spin_same (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) (x k : X) :
    Contact.Row Q x k ↔ ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  have rot := (spin_canonical sym loop run ff fe eq one).1
  constructor
  · intro row
    obtain ⟨u,xu⟩ := one x
    obtain ⟨v,kv⟩ := one k
    have uv := (ir_push_row rot.1 xu kv).mp row
    exact ⟨v,spin_rename xu uv,kv⟩
  rintro ⟨u,xu,ku⟩
  exact (ir_push_row rot.1 xu ku).mpr (fun _ => Iff.rfl)

/-- The converse follows before any recovery of the full solution. -/
theorem spin_exact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  intro k x
  refine ⟨fun p => h k x p.1 p.2,fun same => ?_⟩
  have row := (spin_same sym loop run ff fe eq (spin_reflexive h) x k).mpr same
  exact ⟨.inl row,fun t _ => row t⟩

/-- The proposed test already rules out a live point that is silent
    on its own direction. It would share the output of the blank. -/
theorem spin_detect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k, Q k e → ¬ (∀ t, Contact.A Q k t → ¬ Q k t) := by
  intro k ke miss
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have same := h k o (.inr (fun ⟨t,_,ot⟩ => zero t ot))
    (fun t kt => ⟨fun q => (zero t q).elim,fun q => (miss t kt q).elim⟩)
  have row := (spin_same sym loop run ff fe eq (spin_reflexive h) o k).mpr same
  exact zero e ((row e).mpr ke)

/-- The one-way test supplies both the motion and the column argument. -/
theorem spin_suffices (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,fe,eq,share⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨rot,across⟩ := spin_canonical sym loop run ff fe eq (spin_reflexive share)
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩ (spin_detect sym loop run ff fe eq share)

/-- The solved table supplies the equality at the same marks. -/
theorem spin_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  obtain ⟨sym,loop,_,roots,f,ff,fe,eq,one⟩ := spin_criterion.mp s
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  have point := self_point (contact_direction_iff.mpr s)
  exact ⟨sym,loop,roots,f,ff,fe,eq,fun k x =>
    (point k x).symm.trans (spin_same sym loop run ff fe eq one x k)⟩

/-- At fixed marks the implication already supplies the equality. -/
theorem spin_reduce :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, Contact.A Q k x → Contact.Agree Q k x k →
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u := by
  constructor
  · rintro ⟨sym,loop,roots,f,ff,fe,eq,share⟩
    have off : ¬ ∀ t, Contact.A Q e t := fun all =>
      (spin_quiet sym).mp fe e (local_incidence (all f)) loop
    have run := (lift_square sym loop off).mpr roots
    exact ⟨sym,loop,roots,f,ff,fe,eq,spin_exact sym loop run ff fe eq share⟩
  rintro ⟨sym,loop,roots,f,ff,fe,eq,share⟩
  exact ⟨sym,loop,roots,f,ff,fe,eq,fun k x a b => (share k x).mp ⟨a,b⟩⟩

/-- Joint return of (4) and (5). The unit column, a global motion,
    its period and any scalar or kernel table are absent on the right. -/
theorem spin_recognition :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u :=
  ⟨spin_necessary,fun h => contact_direction_iff.mp (spin_suffices (spin_reduce.mpr h))⟩

#print axioms spin_reflexive
#print axioms spin_same
#print axioms spin_exact
#print axioms spin_detect
#print axioms spin_suffices
#print axioms spin_necessary
#print axioms spin_reduce
#print axioms spin_recognition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
