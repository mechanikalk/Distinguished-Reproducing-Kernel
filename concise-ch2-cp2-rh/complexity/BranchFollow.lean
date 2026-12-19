import BranchWalkReads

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

/-- Agreement inside the requested subtree determines its answer. -/
theorem branch_empty_agreement (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    ∀ k S B, emptyOn k S B → ∀ F G, binary k S F → binary k S G →
      sameOn k S F G → (B F ↔ B G) := by
  intro equal move stage level stable binary finds emptyOn sameOn k S B test F G f g same
  refine (test F f).2.1.trans (Iff.trans ?_ (test G g).2.1.symm)
  constructor
  · rintro no ⟨U,u,p⟩
    exact no ⟨U,u,(same U u).mpr p⟩
  rintro no ⟨U,u,p⟩
  exact no ⟨U,u,(same U u).mp p⟩

/-- Follow the first subtree on a hit and the other one otherwise.
    The selected output responds to the test only on eligible parents. -/
theorem branch_follow (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    let driven := fun n d R Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A, SameRow Q j o → SameRow Q k e → SameViews Q A →
          P j k A (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          emptyOn k S B → P i k S V J → P i k T W L →
          P j l A (fun F => choose (B F) (W F) (V F))
            (fun F U => level k S U ∨ (B F ∧ L F U) ∨ (¬ B F ∧ J F U))) →
        P n d R Y H
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    ∀ n d R Y H, driven n d R Y H → chooses d R Y := by
  intro equal move stage level stable binary root choose finds emptyOn driven sameOn chooses
  intro n d R Y H run
  refine run (fun _ k S V _ => chooses k S V) ?_ ?_
  · intro _ k A _ ke a
    have leaf := branch_leaf_row w ee k ke A a
    have here := (leaf A).mpr (fun _ _ => Iff.rfl)
    refine ⟨?_,fun _ _ _ _ _ _ _ => Iff.rfl⟩
    intro F f
    refine ⟨here,fun p => ⟨A,here,p⟩,?_⟩
    rintro ⟨U,u,p⟩
    exact (f.1 _ _ ((leaf U).mp u)).mpr p
  intro _ _ k l A S T B V W _ _ _ _ hk kk a s z diff test left right
  have cut := branch_two_halves w ee k l hk kk A S T a s z diff
  have lsub (U : X → X → Prop) (u : level k S U) := (cut U).1.mpr (.inl u)
  have rsub (U : X → X → Prop) (u : level k T U) := (cut U).1.mpr (.inr u)
  have lf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k S F :=
    ⟨f.1,fun U u => f.2 U (lsub U u)⟩
  have rf (F : (X → X → Prop) → Prop) (f : binary l A F) : binary k T F :=
    ⟨f.1,fun U u => f.2 U (rsub U u)⟩
  constructor
  · intro F f
    let Z := choose (B F) (W F) (V F)
    have gate := branch_gate X (B F) (B F) (W F) (V F) Q Q
    obtain ⟨bit,no,yes⟩ := test F (lf F f)
    have finish (u : level l A Z) (hit : finds l A F → F Z) : level l A Z ∧ (F Z ↔ finds l A F) :=
      ⟨u,fun h => ⟨Z,u,h⟩,hit⟩
    rcases bit with miss|hit
    · have eq := gate.1 miss
      obtain ⟨v,get⟩ := right.1 F (rf F f)
      refine finish (branch_change Q e o l A _ _ (rsub _ v) (fun i j => (eq i j).symm)) ?_
      rintro ⟨U,u,p⟩
      have other := ((cut U).1.mp u).resolve_left (fun x => no.mp miss ⟨U,x,p⟩)
      exact (f.1 _ _ eq).mpr (get.mpr ⟨U,other,p⟩)
    have eq := gate.2.1 hit
    obtain ⟨v,get⟩ := left.1 F (lf F f)
    exact finish (branch_change Q e o l A _ _ (lsub _ v) (fun i j => (eq i j).symm))
      (fun _ => (f.1 _ _ eq).mpr (get.mpr (yes.mp hit)))
  intro F G f g same
  have l := fun U u => same U (lsub U u)
  have r := fun U u => same U (rsub U u)
  have agree := branch_empty_agreement Q e o k S B test F G (lf F f) (lf G g) l
  exact (branch_gate X _ _ _ _ _ _).2.2 agree
    (right.2 F G (rf F f) (rf G g) r) (left.2 F G (lf F f) (lf G g) l)

#print axioms branch_empty_agreement
#print axioms branch_follow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
