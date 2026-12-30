import RHBlankDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type} {Q : X → X → Prop} {x y k o : X}

/-- Apply (4) and (5) to the same candidate x and reference k. -/
def PointReturn (Q : X → X → Prop) (x k : X) :=
  Contact.A Q k x ∧ Contact.Agree Q k x k

theorem step_refl (Q : X → X → Prop) (k : X) : PointReturn Q k k :=
  ⟨.inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl⟩

/-- On a reflexive table the test at k itself supplies a common
    contact. In (4) only row equality remains possible. -/
theorem step_reflexive (loops : ∀ k, Q k k) :
    ∀ x k, PointReturn Q x k ↔ Contact.Row Q x k := by
  intro x k
  refine ⟨?_,fun row => ⟨.inl row,fun t _ => row t⟩⟩
  rintro ⟨row|apart,same⟩
  · exact row
  exact (apart ⟨k,loops k,(same k (.inl (fun _ => Iff.rfl))).mpr (loops k)⟩).elim

/-- The second application always gives equality of the first table's rows. -/
theorem step_twice (Q : X → X → Prop) :
    ∀ x k, PointReturn (PointReturn Q) x k ↔ Contact.Row (PointReturn Q) x k :=
  step_reflexive (step_refl Q)

/-- A table of row equalities is already fixed. -/
theorem step_rows_fixed {R : X → X → Prop} (h : ∀ x k, Q x k ↔ Contact.Row R x k) :
    ∀ x k, PointReturn Q x k ↔ Q x k := by
  have refl (k : X) := (h k k).mpr (fun _ => Iff.rfl)
  intro x k
  apply (step_reflexive refl x k).trans
  refine ⟨fun row => (row k).mpr (refl k),?_⟩
  intro xk t
  have same := (h x k).mp xk
  exact (h x t).trans (Iff.trans
    ⟨fun xt i => (same i).symm.trans (xt i),fun kt i => (same i).trans (kt i)⟩
    (h k t).symm)

/-- A third application never changes the second. -/
theorem step_stable (Q : X → X → Prop) :
    ∀ x k, PointReturn (PointReturn (PointReturn Q)) x k ↔
      PointReturn (PointReturn Q) x k :=
  step_rows_fixed (step_twice Q)

/-- With a blank, exact return after one application characterizes
    recognition of all original rows. No symmetry of Q is needed. -/
theorem step_fixed (zero : ∀ t, ¬ Q o t) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  constructor
  · intro fixed
    apply (blank_switch zero).mpr
    intro k
    have flip (x y : X) (h : PointReturn Q x y) : PointReturn Q y x := by
      have row := (step_twice Q x y).mp ((fixed x y).mpr h)
      exact (fixed y x).mp ((step_twice Q y x).mpr (fun t => (row t).symm))
    exact ⟨fun h => (flip o k ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),h⟩).2,
      fun h => (flip k o ⟨.inr (fun ⟨t,ot,_⟩ => zero t ot),h⟩).2⟩
  intro point
  exact step_rows_fixed (R:=Q) (fun x k => (point k x).symm)

#print axioms PointReturn
#print axioms step_refl
#print axioms step_reflexive
#print axioms step_twice
#print axioms step_rows_fixed
#print axioms step_stable
#print axioms step_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
