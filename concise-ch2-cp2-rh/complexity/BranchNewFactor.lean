import BranchInputChain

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

/-- A single release has the same multiplicative effect in every
    context where that parent was absent. The factor is the unique
    transition from the empty response to the singleton response. -/
theorem branch_new_factor (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let edge := fun A B T => SameViews Q T ∧ equal (ReadThrough Q A T) B
    ∀ d R W, balanced d R W →
      ∀ A, level d R A → ∀ T, edge (W off) (W (equal A)) T →
      ∀ F G, binary d R F → binary d R G → ¬ F A →
        (∀ U, level d R U → (G U ↔ F U ∨ equal A U)) →
          equal (ReadThrough Q (W F) T) (W G) := by
  intro equal move stage level stable binary off shuffle balanced edge d R W law A a T ratio F G f g no add
  have zero : binary d R off :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have base := law.1 off zero
  have y := law.1 F f
  have single := branch_table_test w ee d R A a
  have swap : shuffle d R (equal A) F off G := by
    intro U u
    rcases single.2 U u with eq|ne
    · have notF : ¬ F U := fun p => no ((f.1 A U eq).mpr p)
      exact .inr ⟨⟨fun p => (add U u).mpr (.inr p),fun _ => eq⟩,
        ⟨fun p => (notF p).elim,fun h => (h ee).elim⟩⟩
    exact .inl ⟨⟨fun p => (ne p).elim,fun h => (h ee).elim⟩,
      ⟨fun p => (add U u).mpr (.inl p),fun p => ((add U u).mp p).resolve_right ne⟩⟩
  have pair := law.2 _ _ _ _ single f zero g swap
  have flip := branch_product_congr (Q:=Q) (show equal (W off) (W off) from fun _ _ => Iff.rfl)
    (branch_commute w ee y ratio.1)
  have put := branch_product_congr (Q:=Q) ratio.2 (show equal (W F) (W F) from fun _ _ => Iff.rfl)
  exact branch_cancel_table w ee base (views_product w.1 y ratio.1) (law.1 G g)
    (fun i j => (flip i j).trans ((views_associate base ratio.1 y w.1 i j).symm.trans
      ((put i j).trans (pair i j))))

#print axioms branch_new_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
