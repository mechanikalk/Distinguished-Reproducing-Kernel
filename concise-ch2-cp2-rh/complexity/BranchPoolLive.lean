import BranchPoolReindex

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

/-- Any fixed expression that ever returns a live
    table from the sibling union is itself fixed on all inputs.
    In particular a supplied output cannot vary on any domain. -/
theorem branch_pool_live (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R W, poolTerm m R W →
      (fixedLive W ∨ ∀ F, binary d R F → ¬ SameViews Q (W (siblings F))) ∧
      ∀ F G, binary d R F → binary d R G → named (W (siblings F)) → named (W (siblings G)) →
        equal (W (siblings F)) (W (siblings G)) := by
  intro equal move stage level stable binary blank named raw flip
  intro poolTerm fixedLive siblings
  let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
  let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
  let onlySingle := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F i j, W F i j → sparse d R F ∧ finds d R F
  intro d m hd step R W tree
  have lift := (branch_pool_children w ee face sq miss turn d m hd step R).2
  have none (U : ((X → X → Prop) → Prop) → X → X → Prop) (one : onlySingle m R U)
      (F : (X → X → Prop) → Prop) (f : binary d R F) : blank (U (siblings F)) := by
    intro i j hit
    obtain ⟨thin,yes⟩ := one _ i j hit
    exact (lift F f).2.2.mp thin ((lift F f).2.1.mp yes)
  have shape : fixedLive W ∨ ∀ F, binary d R F → ¬ SameViews Q (W (siblings F)) := by
    rcases branch_pool_normal w ee m R W tree with known|image|one
    · exact .inl known
    · have row := branch_pool_row Q e o m R (fun _ => Q)
        (.inl ⟨Q,views_self Q,fun _ _ _ => Iff.rfl⟩)
      have vanish := none _ (branch_pool_collision w ee m R _ _ image row)
      refine .inr ?_
      intro F f live
      obtain ⟨j,hit⟩ := (branch_identify w ee live).1
      exact vanish F f e j ((views_right_unit live e j).mpr hit)
    refine .inr ?_
    intro F f live
    obtain ⟨j,hit⟩ := (branch_identify w ee live).1
    exact none _ one F f e j hit
  refine ⟨shape,?_⟩
  intro F G f g left right i j
  rcases shape with ⟨_,_,eq⟩|no
  · exact (eq _ i j).trans (eq _ i j).symm
  exact ⟨fun p => ((left.resolve_left (no F f)) i j p).elim,
    fun p => ((right.resolve_left (no G g)) i j p).elim⟩

#print axioms branch_pool_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
