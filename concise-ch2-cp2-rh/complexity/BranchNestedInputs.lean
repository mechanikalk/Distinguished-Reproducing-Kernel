import BranchShuffle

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

/-- For any map satisfying the exchange law, detecting an empty
    family is equivalent to distinguishing all strictly nested
    inputs. Cancel the common part and compare the difference with
    the empty input. -/
theorem branch_nested_inputs (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let nested := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → F U → G U
    ∀ d R W, balanced d R W →
      (∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)) ∧
      (detects d R W ↔ ∀ F G, binary d R F → binary d R G → nested d R F G →
        (equal (W F) (W G) ↔ sameOn d R F G)) := by
  intro equal move stage level stable binary finds sameOn off shuffle balanced detects nested d R W b
  have zero : binary d R off :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have congr (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G)
      (same : sameOn d R F G) : equal (W F) (W G) :=
    branch_cancel_table w ee (b.1 off zero) (b.1 F f) (b.1 G g)
      (b.2 off F off G zero f zero g (fun A a => .inl ⟨Iff.rfl,same A a⟩))
  refine ⟨congr,?_,?_⟩
  · intro test F G f g le
    refine ⟨?_,congr F G f g⟩
    intro eq
    let H := fun U => G U ∧ ¬ F U
    have h : binary d R H := by
      refine ⟨?_,?_⟩
      · intro U V uv
        have p := f.1 U V uv
        have q := g.1 U V uv
        exact ⟨fun a => ⟨q.mp a.1,fun z => a.2 (p.mpr z)⟩,
          fun a => ⟨q.mpr a.1,fun z => a.2 (p.mp z)⟩⟩
      intro U u
      rcases g.2 U u with yes|no
      · rcases f.2 U u with p|p
        · exact .inr (fun z => z.2 p)
        exact .inl ⟨yes,p⟩
      exact .inr (fun z => no z.1)
    have pair : shuffle d R F H G off := by
      intro U u
      rcases f.2 U u with p|p
      · exact .inl ⟨⟨le U u,fun _ => p⟩,⟨fun z => (z.2 p).elim,fun z => (z ee).elim⟩⟩
      exact .inr ⟨⟨fun z => (p z).elim,fun z => (z ee).elim⟩,
        ⟨fun z => z.1,fun z => ⟨z,p⟩⟩⟩
    have pairEq := b.2 F H G off f h g zero pair
    have moveG := branch_product_congr (Q:=Q) eq (show equal (W off) (W off) from fun _ _ => Iff.rfl)
    have out := branch_cancel_table w ee (b.1 F f) (b.1 off zero) (b.1 H h)
      (fun i j => (moveG i j).trans (pairEq i j).symm)
    have no := (test H h).mp out
    exact fun U u => ⟨le U u,fun p => (f.2 U u).resolve_right (fun z => no ⟨U,u,p,z⟩)⟩
  intro all F f
  have cmp := all off F zero f (fun _ _ h => (h ee).elim)
  refine cmp.trans ⟨?_,?_⟩
  · rintro same ⟨A,a,p⟩
    exact (same A a).mpr p ee
  exact fun no A a => ⟨fun z => (z ee).elim,fun p => (no ⟨A,a,p⟩).elim⟩

#print axioms branch_nested_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
