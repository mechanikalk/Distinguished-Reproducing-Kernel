import BranchLocalRelax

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

/-- Fixing a definite answer acts on every name of one parent.
    It preserves binary inputs and pointwise agreement. Inputs
    already giving that answer agree with their images on the level. -/
theorem branch_fix_parent (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fixAt := fun (A : X → X → Prop) (p : Prop) (F : ((X → X → Prop) → Prop)) U =>
      (equal A U ∧ p) ∨ (¬ equal A U ∧ F U)
    ∀ d R A, level d R A → ∀ p : Prop, p ∨ ¬ p →
      (∀ F, binary d R F → binary d R (fixAt A p F)) ∧
      (∀ F, fixAt A p F A ↔ p) ∧
      (∀ (F G : (X → X → Prop) → Prop) U, (F U ↔ G U) → (fixAt A p F U ↔ fixAt A p G U)) ∧
      ∀ F, binary d R F → (F A ↔ p) → sameOn d R F (fixAt A p F) := by
  intro equal move stage level stable binary sameOn fixAt d R A a p bit
  have pin := branch_table_test w ee d R A a
  have here (F : (X → X → Prop) → Prop) (U : X → X → Prop) (au : equal A U) :
      fixAt A p F U ↔ p :=
    ⟨fun z => (z.resolve_right (fun q => q.1 au)).2,fun z => .inl ⟨au,z⟩⟩
  have away (F : (X → X → Prop) → Prop) (U : X → X → Prop) (ne : ¬ equal A U) :
      fixAt A p F U ↔ F U :=
    ⟨fun z => (z.resolve_left (fun q => ne q.1)).2,fun z => .inr ⟨ne,z⟩⟩
  have change (F G : (X → X → Prop) → Prop) (U V : X → X → Prop)
      (h : equal A U ↔ equal A V) (g : F U ↔ G V) : fixAt A p F U ↔ fixAt A p G V := by
    constructor
    · rintro (y|n)
      · exact .inl ⟨h.mp y.1,y.2⟩
      exact .inr ⟨fun v => n.1 (h.mpr v),g.mp n.2⟩
    rintro (y|n)
    · exact .inl ⟨h.mpr y.1,y.2⟩
    exact .inr ⟨fun u => n.1 (h.mp u),g.mpr n.2⟩
  refine ⟨?_,fun F => here F A (fun _ _ => Iff.rfl),fun F G U => change F G U U Iff.rfl,?_⟩
  · intro F f
    refine ⟨fun U V uv => change F F U V (pin.1 U V uv) (f.1 U V uv),?_⟩
    intro U u
    rcases pin.2 U u with au|ne
    · rcases bit with yes|no
      · exact .inl ((here F U au).mpr yes)
      exact .inr (fun z => no ((here F U au).mp z))
    rcases f.2 U u with yes|no
    · exact .inl ((away F U ne).mpr yes)
    exact .inr (fun z => no ((away F U ne).mp z))
  intro F f eq U u
  rcases pin.2 U u with au|ne
  · exact (f.1 A U au).symm.trans (eq.trans (here F U au).symm)
  exact (away F U ne).symm

#print axioms branch_fix_parent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
