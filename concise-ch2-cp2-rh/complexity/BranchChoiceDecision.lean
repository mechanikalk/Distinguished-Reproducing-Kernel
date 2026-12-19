import BranchContextChoice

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

/-- Search the two parts of the tree in succession. If no subtree
    passes throughout, each proposed common terminal has a specific
    failing continuation at each earlier context. -/
theorem branch_choice_decision (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let serves := fun d h R (F : (X → X → Prop) → Prop) A U =>
      level d R U ∧ ∀ B, level h A B → F (ReadThrough Q B U)
    let picks := fun d q h R F (W : (X → X → Prop) → X → X → Prop) =>
      (∀ A, level q Q A → serves d h R F A (W A)) ∧
      ∀ A B, level q Q A → level q Q B → equal A B → equal (W A) (W B)
    let blocked := fun d q h R (F : (X → X → Prop) → Prop) =>
      ∀ A, level q Q A → ∀ U, level d R U →
        ∃ B, level h A B ∧ ¬ F (ReadThrough Q B U)
    ∀ t j k q h n d, IntrinsicSum Q e e t → rpow_at Q e o t j q → rpow_at Q e o t k h →
      IntrinsicSum Q j k n → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        ((∃ W, picks d q h R F W) ∨ blocked d q h R F) ∧
        (blocked d q h R F ↔ ¬ ∃ W, picks d q h R F W) := by
  intro equal move stage level stable binary serves picks blocked t j k q h n d two jq kh jk nd R r F ok
  have nest := branch_nested w ee t j k q h n d two jq kh jk nd
  have law := branch_common_witness w ee face turn t j k q h n d two jq kh jk nd R F ok.1
  let good := fun Z => ∀ V, level h Z V → F V
  have bad := branch_negate Q e o d R F ok
  have check (Z : X → X → Prop) (z : level q R Z) :
      (∃ V, level h Z V ∧ ¬ F V) ∨ good Z := by
    have test : binary h Z (fun V => ¬ F V) :=
      ⟨bad.1,fun V v => bad.2 V ((nest R V).mpr ⟨Z,z,v⟩)⟩
    rcases branch_decision w ee supply t k h two kh Z (branch_last Q e o q R Z z) _ test with v|none
    · exact .inl v
    exact .inr (fun V v => (ok.2 V ((nest R V).mpr ⟨Z,z,v⟩)).resolve_right (none V v))
  have outer : binary q R good := by
    constructor
    · intro Z Y eq
      have move' := branch_reparent Q e o h Z Y eq
      exact ⟨fun yes V v => yes V ((move' V).mpr v),fun yes V v => yes V ((move' V).mp v)⟩
    intro Z z
    rcases check Z z with ⟨V,v,no⟩|yes
    · exact .inr (fun all => no (all V v))
    exact .inl yes
  have incompatible : blocked d q h R F → ¬ ∃ W, picks d q h R F W := by
    rintro no ⟨W,sel⟩
    have unit := branch_unit_return w q (branch_power_cancel w two jq).1
    obtain ⟨B,b,miss⟩ := no Q unit _ (sel.1 Q unit).1
    exact miss ((sel.1 Q unit).2 B b)
  suffices split : (∃ W, picks d q h R F W) ∨ blocked d q h R F from
    ⟨split,incompatible,fun no => split.resolve_left no⟩
  rcases branch_decision w ee supply t j q two jq R r good outer with win|none
  · exact .inl (law.1.mpr win)
  right
  intro A a U u
  obtain ⟨Y,y,v⟩ := (nest R U).mp u
  have z := (branch_terminal_product w ee q Q R A Y a y R).mpr
    (fun _ _ => views_through y.1 (fun _ => Iff.rfl))
  obtain ⟨lift,up,_⟩ := branch_section w ee face turn t k h two kh
  have ex := up A (branch_last Q e o q Q A a)
  exact (branch_fill_test w ee h A Y U ⟨_,ex⟩ v _ bad.1).2.mpr
    ((check _ z).resolve_right (none _ z))

#print axioms branch_choice_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
