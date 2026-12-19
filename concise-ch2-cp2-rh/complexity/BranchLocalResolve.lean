import BranchLocalArchive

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

/-- Decide existence on binary inputs by testing the corresponding
    predicate on the archive. Every eligible table has a representative,
    and all its representatives give the same answer. -/
theorem branch_local_resolve (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    ∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
      ∀ R Y, archive d R b Y → resolves d R := by
  intro equal move stage level stable binary sameOn fits reflects outputs archive clear resolves
  intro t d b two power R Y book C test
  let H := fun T => ∃ F, binary d R F ∧ equal (Y F) T ∧ C F
  have ok : binary b Q H := by
    constructor
    · intro U V eq
      constructor
      · rintro ⟨F,f,u,c⟩
        exact ⟨F,f,fun i j => (u i j).trans (eq i j),c⟩
      rintro ⟨F,f,v,c⟩
      exact ⟨F,f,fun i j => (v i j).trans (eq i j).symm,c⟩
    intro T t
    obtain ⟨F,f,u⟩ := (book.2.2 T).mpr t
    rcases test.1 F f with yes|no
    · exact .inl ⟨F,f,u,yes⟩
    refine .inr ?_
    rintro ⟨G,g,v,c⟩
    have same := (book.2.1 F G f g).mp (fun i j => (u i j).trans (v i j).symm)
    exact no ((test.2 F G f g same).mpr c)
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t d b two power
  have sel := rule Q H (views_self Q) ok
  rcases ok.2 _ sel.1 with ⟨F,f,_,c⟩|missed
  · exact .inl ⟨F,f,c⟩
  refine .inr ?_
  rintro ⟨F,f,c⟩
  exact missed (sel.2.1.mpr ⟨Y F,book.1 F f,F,f,fun _ _ => Iff.rfl,c⟩)

#print axioms branch_local_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
