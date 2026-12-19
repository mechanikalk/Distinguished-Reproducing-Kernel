import BranchFill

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

/-- For a single earlier context to allow a common choice, an entire
    subtree must pass. One such subtree supplies a single rule on all
    earlier contexts, using the same lift and target throughout. -/
theorem branch_common_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let whole := fun q h R (F : (X → X → Prop) → Prop) =>
      ∃ Z, level q R Z ∧ ∀ V, level h Z V → F V
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    ∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
      IntrinsicSum Q j k n → rpow_at Q e o t n d →
      ∀ R F, stable F →
        ((∃ W, picks d q h R F W) ↔ whole q h R F) ∧
        ∀ A, level q Q A → ((∃ U, serves d h R F A U) ↔ whole q h R F) := by
  intro equal move stage level stable whole serves picks t j k q h n d two jq kh jk nd R F ok
  have nest := branch_nested w ee t j k q h n d two jq kh jk nd
  have hq := (branch_power_cancel w two jq).1
  obtain ⟨lift,up,name⟩ := branch_section w ee face turn t k h two kh
  have needed (A : X → X → Prop) (a : level q Q A) :
      (∃ U, serves d h R F A U) → whole q h R F := by
    rintro ⟨U,u,yes⟩
    obtain ⟨Y,y,v⟩ := (nest R U).mp u
    have z := (branch_terminal_product w ee q Q R A Y a y R).mpr
      (fun _ _ => views_through y.1 (fun _ => Iff.rfl))
    have a' := branch_last Q e o q Q A a
    exact ⟨_,z,(branch_fill_test w ee h A Y U ⟨_,up A a'⟩ v F ok).1.mp yes⟩
  have enough : whole q h R F → ∃ W, picks d q h R F W := by
    rintro ⟨Z,z,all⟩
    let edge := fun A Z Y => SameViews Q Y ∧ equal (ReadThrough Q A Y) Z
    let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
    have reach := branch_solve_depth w ee q hq R
    have good (A : X → X → Prop) (a : level q Q A) :=
      branch_last Q e o q R (solve A Z) (reach A Z a z).1
    refine ⟨fun A => lift (solve A Z),?_,?_⟩
    · intro A a
      obtain ⟨y,prod⟩ := reach A Z a z
      have v := up _ (good A a)
      refine ⟨(nest R _).mpr ⟨_,y,v⟩,?_⟩
      intro B b
      exact all _ ((branch_terminal_product w ee h A _ B _ b v Z).mpr prod)
    intro A B a b ab
    have law := branch_solve w ee A Z (branch_last Q e o q Q A a) (branch_last Q e o q R Z z)
    exact (name _ _ (good A a) (good B b)).mpr (law.2.2 B Z ab (fun _ _ => Iff.rfl))
  have unit := branch_unit_return w q hq
  refine ⟨⟨?_,enough⟩,?_⟩
  · rintro ⟨W,sel⟩
    exact needed Q unit ⟨_,sel.1 Q unit⟩
  intro A a
  refine ⟨needed A a,?_⟩
  intro all
  obtain ⟨W,sel⟩ := enough all
  exact ⟨_,sel.1 A a⟩

#print axioms branch_common_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
