import BranchReturnSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Which supplied tables survive composition with themselves?
    Cancellation forces the unit for a live table. The blank table
    absorbs a product on either side. The unit contact reads the
    full multiplication law on these two possibilities. -/
theorem branch_repeatable (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let repeats := fun A => named A ∧ equal (ReadThrough Q A A) A
    (∀ A, repeats A ↔ equal A Q ∨ blank A) ∧
    ∀ A B, repeats A → repeats B →
      repeats (ReadThrough Q A B) ∧
      ∀ i j, ReadThrough Q A B i j ↔ Q i j ∧ A e e ∧ B e e := by
  intro equal blank named repeats
  have q := views_self Q
  have law (A : X → X → Prop) : repeats A ↔ equal A Q ∨ blank A := by
    constructor
    · rintro ⟨a,eq⟩
      rcases a with v|nil
      · exact .inl (branch_cancel_table w ee v v q
          (fun i j => (eq i j).trans (views_right_unit v i j).symm))
      exact .inr nil
    rintro (eq|nil)
    · have v := views_congr q (S:=A) (fun i j => (eq i j).symm)
      exact ⟨.inl v,fun i j => (branch_product_congr (Q:=Q)
        (show equal A A from fun _ _ => Iff.rfl) eq i j).trans (views_right_unit v i j)⟩
    refine ⟨.inr nil,?_⟩
    intro i j
    refine ⟨?_,fun p => (nil i j p).elim⟩
    rintro ⟨x,_,p⟩
    exact (nil x j p).elim
  refine ⟨law,?_⟩
  intro A B a b
  have none (no : ¬ A e e ∨ ¬ B e e) : blank (ReadThrough Q A B) := by
    intro i j h
    obtain ⟨k,z,p,u,_⟩ := branch_product_contact w ee A B a.1 b.1 i j h
    have first := ((law A).mp a).resolve_right (fun nil => nil i k p)
    have second := ((law B).mp b).resolve_right (fun nil => nil z j u)
    rcases no with h|h
    · exact h ((first e e).mpr ee)
    exact h ((second e e).mpr ee)
  have stop (no : ¬ A e e ∨ ¬ B e e) :
      repeats (ReadThrough Q A B) ∧ ∀ i j, ReadThrough Q A B i j ↔ Q i j ∧ A e e ∧ B e e := by
    refine ⟨(law _).mpr (.inr (none no)),?_⟩
    intro i j
    refine ⟨fun p => (none no i j p).elim,?_⟩
    rintro ⟨_,p,u⟩
    rcases no with h|h
    · exact (h p).elim
    exact (h u).elim
  rcases (law A).mp a with aq|nil
  · rcases (law B).mp b with bq|nil
    · have eq : equal (ReadThrough Q A B) Q := fun i j =>
        (branch_product_congr (Q:=Q) aq bq i j).trans (views_right_unit q i j)
      exact ⟨(law _).mpr (.inl eq),fun i j =>
        ⟨fun p => ⟨(eq i j).mp p,(aq e e).mpr ee,(bq e e).mpr ee⟩,fun p => (eq i j).mpr p.1⟩⟩
    exact stop (.inr (nil e e))
  exact stop (.inl (nil e e))

#print axioms branch_repeatable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
