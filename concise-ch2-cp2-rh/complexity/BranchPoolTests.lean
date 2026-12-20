import BranchPoolSignal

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

/-- The raw cells include all parent questions.
    One further cell from the same input detects exactly one
    marked parent up to agreement, and its answer is definite. -/
theorem branch_pool_tests (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let markTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ A, level d R A ∧ ∀ F, B F ↔ F A
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (∀ B, markTests d R B → poolTests d R B) ∧
        poolTests d R (fun F => sparse d R F ∧ finds d R F) ∧
        ∀ F, binary d R F →
          (sparse d R F ∧ finds d R F) ∨ ¬ (sparse d R F ∧ finds d R F) := by
  intro equal move stage level stable binary finds blank named sparse
  intro raw flip markTests poolTerm poolTests
  intro t n d two power R r
  obtain ⟨j,_,read⟩ := branch_pool_signal w ee back face sq miss turn t n d two power R r
  refine ⟨?_,⟨fun F => ReadThrough Q (raw d R F) (flip (raw d R F)),e,j,
    fun _ start _ rev mul => mul _ _ start (rev _ start),read⟩,?_⟩
  · rintro B ⟨A,a,law⟩
    have live := branch_last Q e o d R A a
    obtain ⟨k,hit⟩ := (branch_identify w ee live).1
    refine ⟨raw d R,e,k,fun _ start _ _ _ => start,?_⟩
    intro F f
    refine Iff.trans ?_ (law F).symm
    refine ⟨?_,fun x => ⟨A,a,x,hit⟩⟩
    rintro ⟨U,u,x,h⟩
    have eq := ((branch_identify w ee live).2 e k hit U (branch_last Q e o d R U u)).mp h
    exact (f.1 A U eq).mpr x
  intro F f
  obtain ⟨existsMark,one⟩ := branch_pool_count w ee back face sq miss turn t n d two power R r F f
  rcases one with y|n
  · rcases existsMark with yes|no
    · exact .inl ⟨y,yes⟩
    exact .inr (fun p => no p.2)
  exact .inr (fun p => n p.1)

#print axioms branch_pool_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
