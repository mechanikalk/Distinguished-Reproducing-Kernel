import BranchOneBit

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

/-- Recover the answers on retained parents from the output table.
    When at most one parent is missing, the restricted selector has
    the same result on this recovery as on the original question. -/
theorem branch_partial_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let thin := fun d R (H : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → ¬ H A → ¬ H B → equal A B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ H, binary d R H → thin d R H →
        ∀ W, tracks d R H W → selects d R W := by
  intro equal move stage level stable binary finds selects tracks thin
  intro t n d two power R r H ok small W law
  obtain ⟨select,rule⟩ := branch_restricted_choice w ee back face sq miss turn t n d two power R r H ok small
  let recover := fun T U => H U ∧ ∃ F, binary d R F ∧ equal (W F) T ∧ F U
  refine ⟨fun T => select (recover T),?_⟩
  intro F f T eq
  have read (U : X → X → Prop) (u : level d R U) (h : H U) : F U ↔ recover T U := by
    refine ⟨fun p => ⟨h,F,f,eq,p⟩,?_⟩
    rintro ⟨_,G,g,z,p⟩
    exact ((law G F g f).mp (fun i j => (z i j).trans (eq i j).symm) U u h).mp p
  have good : binary d R (recover T) := by
    constructor
    · intro U V uv
      constructor
      · rintro ⟨h,G,g,z,p⟩
        exact ⟨(ok.1 U V uv).mp h,G,g,z,(g.1 U V uv).mp p⟩
      rintro ⟨h,G,g,z,p⟩
      exact ⟨(ok.1 U V uv).mpr h,G,g,z,(g.1 U V uv).mpr p⟩
    intro U u
    rcases ok.2 U u with h|no
    · rcases f.2 U u with p|fail
      · exact .inl ((read U u h).mp p)
      exact .inr (fun v => fail ((read U u h).mpr v))
    exact .inr (fun v => no v.1)
  obtain ⟨_,pass,name⟩ := rule F f
  have same := name (recover T) good read
  exact ⟨(rule (recover T) good).1,fun hit => (f.1 _ _ same).mp (pass hit)⟩

#print axioms branch_partial_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
