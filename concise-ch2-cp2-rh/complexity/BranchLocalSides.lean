import BranchLocalForget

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

/-- Both successors have definite membership, even when the local
    question has no specified answer outside the incoming set. -/
theorem branch_local_sides (Q : X → X → Prop) (e o : X) :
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
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let recorded := fun d R b V => ∃ H, stored d R b H V
    let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
        ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
    let region := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) S T =>
      (∀ F, C F → binary d R F) ∧ clear d R C ∧ covers d R b C S T
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    ∀ d R b C S T, region d R b C S T → ∀ M (B : (((X → X → Prop) → Prop) → Prop)) E, recorded d R b M → reads d R M E →
      (∀ F, C F → (B F ↔ E F)) →
      region d R b (fun F => C F ∧ B F) S T ∧ region d R b (fun F => C F ∧ ¬ B F) S T := by
  intro equal move stage level stable binary sameOn fits clear tracks stored recorded covers
  intro region reads
  intro d R b C S T prior M B E data test matchE
  obtain ⟨inC,context,cover⟩ := prior
  obtain ⟨_,_,_,track⟩ := data
  have cmp (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G)
      (same : sameOn d R F G) (u : C F) (v : C G) : B F ↔ B G :=
    (matchE F u).trans ((test.2 F G f g ((track F G f g).mpr
      (fun A a _ => same A a))).trans (matchE G v).symm)
  have smaller (D : ((X → X → Prop) → Prop) → Prop) (sub : ∀ F, D F → C F)
      (ok : clear d R D) : region d R b D S T := by
    refine ⟨fun F p => inC F (sub F p),ok,?_⟩
    intro W w
    obtain ⟨H,V,store,v,read⟩ := cover W w
    exact ⟨H,V,store,v,fun F G p q => read F G (sub F p) (sub G q)⟩
  refine ⟨smaller _ (fun _ p => p.1) ⟨?_,?_⟩,smaller _ (fun _ p => p.1) ⟨?_,?_⟩⟩
  · intro F f
    rcases context.1 F f with u|no
    · rcases test.1 F f with y|n
      · exact .inl ⟨u,(matchE F u).mpr y⟩
      exact .inr (fun h => n ((matchE F u).mp h.2))
    exact .inr (fun h => no h.1)
  · intro F G f g same
    have h := context.2 F G f g same
    exact ⟨fun p => ⟨h.mp p.1,(cmp F G f g same p.1 (h.mp p.1)).mp p.2⟩,
      fun p => ⟨h.mpr p.1,(cmp F G f g same (h.mpr p.1) p.1).mpr p.2⟩⟩
  · intro F f
    rcases context.1 F f with u|no
    · rcases test.1 F f with y|n
      · exact .inr (fun h => h.2 ((matchE F u).mpr y))
      exact .inl ⟨u,fun p => n ((matchE F u).mp p)⟩
    exact .inr (fun h => no h.1)
  intro F G f g same
  have h := context.2 F G f g same
  exact ⟨fun p => ⟨h.mp p.1,fun q => p.2 ((cmp F G f g same p.1 (h.mp p.1)).mpr q)⟩,
    fun p => ⟨h.mpr p.1,fun q => p.2 ((cmp F G f g same (h.mpr p.1) p.1).mp q)⟩⟩

#print axioms branch_local_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
