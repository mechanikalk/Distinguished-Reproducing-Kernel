import BranchInvolution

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

/-- The same change of context may be applied to either terminal.
    Their answers agree in every such comparison exactly when the
    transition between them preserves the test throughout the fiber. -/
theorem branch_context (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ d R U V A, level d R U → level d R V → edge U V A →
      ∀ F, stable F → (same d F U V ↔ holds d R F A) := by
  intro equal move stage level stable same holds edge d R U V A u _ a F ok
  have h := branch_last Q e o d R U u
  have shift (B : X → X → Prop) (b : level d Q B) :
      equal (ReadThrough Q (ReadThrough Q B U) A) (ReadThrough Q B V) := by
    have z := branch_product_congr (Q:=Q) (show equal B B from fun _ _ => Iff.rfl) a.2
    exact fun i j => (views_associate (branch_last Q e o d Q B b) h a.1 w.1 i j).trans (z i j)
  constructor
  · intro cmp W z
    obtain ⟨B,b,link,_⟩ := branch_transitive w ee d R U W u z
    have bu : equal (ReadThrough Q B U) W :=
      fun i j => (branch_commute w ee link.1 h i j).trans (link.2 i j)
    have wa := branch_product_congr (Q:=Q) bu (show equal A A from fun _ _ => Iff.rfl)
    exact (ok _ _ bu).symm.trans ((cmp B b).trans
      ((ok _ _ (shift B b)).symm.trans (ok _ _ wa)))
  intro fixed B b
  have bu := (branch_terminal_product w ee d Q R B U b u R).mpr
    (fun _ _ => views_through u.1 (fun _ => Iff.rfl))
  exact (fixed _ bu).trans (ok _ _ (shift B b))

/-- An undetected change between two distinct terminals forces the
    test to ignore the exchange given by the compact face everywhere.
    The argument also works when no decision for the test is given. -/
theorem branch_period (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let holds := fun d R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level d R U → (F U ↔ F (ReadThrough Q U A))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R F, stable F → ∀ U V, level d R U → level d R V →
        same d F U V → ¬ equal U V → holds d R F (Links K) := by
  intro equal move stage level stable same holds t n d two power R F ok U V u v cmp diff
  obtain ⟨A,a,step,_⟩ := branch_transitive w ee d R U V u v
  have first := (branch_context w ee d R U V A u v step F ok).mp cmp
  have non : ¬ equal A Q := by
    intro unit
    have z := branch_product_congr (Q:=Q) (show equal U U from fun _ _ => Iff.rfl) unit
    have h := branch_last Q e o d R U u
    exact diff (fun i j => (views_right_unit h i j).symm.trans ((z i j).symm.trans (step.2 i j)))
  let H := fun B => level d Q B ∧ holds d R F B
  have respects : stable H := by
    have change {B C : X → X → Prop} (bc : equal B C) (b : H B) : H C := by
      refine ⟨branch_change Q e o d Q B C b.1 bc,?_⟩
      intro W z
      exact (b.2 W z).trans (ok _ _ (branch_product_congr (Q:=Q)
        (show equal W W from fun _ _ => Iff.rfl) bc))
    exact fun _ _ bc => ⟨change bc,change (fun i j => (bc i j).symm)⟩
  have advance (B : X → X → Prop) (b : SameViews Q B) (hb : H B) : H (ReadThrough Q B B) := by
    refine ⟨(branch_terminal_product w ee d Q Q B B hb.1 hb.1 Q).mpr (views_right_unit (views_self Q)),?_⟩
    intro W z
    have wb := (branch_terminal_product w ee d R Q W B z hb.1 R).mpr (views_right_unit z.1)
    have assoc := views_associate (branch_last Q e o d R W z) b b w.1
    exact (hb.2 W z).trans ((hb.2 _ wb).trans (ok _ _ assoc))
  exact (branch_involution w ee face sq miss t n d two power A a non H respects ⟨a,first⟩ advance).2

#print axioms branch_context
#print axioms branch_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
