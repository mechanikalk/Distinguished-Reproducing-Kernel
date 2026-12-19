import BranchSolve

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

/-- Vary the context below A while holding one terminal U fixed.
    The products fill the entire subtree over the product of the
    preceding tables. The reverse implication derives coverage by a common change of context. -/
theorem branch_fill (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ h A Y U, (∃ B, level h A B) → level h Y U →
      ∀ V, level h (ReadThrough Q A Y) V ↔
        ∃ B, level h A B ∧ equal (ReadThrough Q B U) V := by
  intro equal move stage level h A Y U some u V
  have enter (B : X → X → Prop) (b : level h A B) :=
    (branch_terminal_product w ee h A Y B U b u (ReadThrough Q A Y)).mpr (fun _ _ => Iff.rfl)
  constructor
  · intro v
    obtain ⟨X',x⟩ := some
    obtain ⟨C,c,act,_⟩ := branch_transitive w ee h _ _ V (enter X' x) v
    have z := (branch_terminal_product w ee h Q A C X' c x A).mpr
      (fun _ _ => views_through x.1 (fun _ => Iff.rfl))
    have hx := branch_last Q e o h A X' x
    have hu := branch_last Q e o h Y U u
    have assoc := views_associate act.1 hx hu w.1
    have flip := branch_commute w ee act.1 (views_product w.1 hx hu)
    exact ⟨_,z,fun i j => (assoc i j).trans ((flip i j).trans (act.2 i j))⟩
  rintro ⟨B,b,eq⟩
  exact branch_change Q e o h _ _ V (enter B b) eq

/-- The same range controls the two questions of succeeding somewhere
    and succeeding throughout a group of contexts. -/
theorem branch_fill_test (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    ∀ h A Y U, (∃ B, level h A B) → level h Y U →
      ∀ F, stable F →
        ((∀ B, level h A B → F (ReadThrough Q B U)) ↔
         ∀ V, level h (ReadThrough Q A Y) V → F V) ∧
        ((∃ B, level h A B ∧ F (ReadThrough Q B U)) ↔
         ∃ V, level h (ReadThrough Q A Y) V ∧ F V) := by
  intro equal move stage level stable h A Y U some u F ok
  have all := branch_fill w ee h A Y U some u
  have enter (B : X → X → Prop) (b : level h A B) :=
    (all (ReadThrough Q B U)).mpr ⟨B,b,fun _ _ => Iff.rfl⟩
  constructor
  · constructor
    · intro yes V v
      obtain ⟨B,b,eq⟩ := (all V).mp v
      exact (ok _ _ eq).mp (yes B b)
    exact fun yes B b => yes _ (enter B b)
  constructor
  · rintro ⟨B,b,p⟩
    exact ⟨_,enter B b,p⟩
  rintro ⟨V,v,p⟩
  obtain ⟨B,b,eq⟩ := (all V).mp v
  exact ⟨B,b,(ok _ _ eq).mpr p⟩

#print axioms branch_fill
#print axioms branch_fill_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
