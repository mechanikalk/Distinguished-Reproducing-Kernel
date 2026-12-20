import BranchPoolLiteral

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

/-- The observations of arbitrary expressions on
    the doubled input read precisely individual parents, on
    every collection of binary markings. -/
theorem branch_pool_parents (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, (∀ F, C F → binary d R F) →
        readsParents d R C (childTests d R) := by
  intro equal move stage level stable binary blank named raw flip
  intro readsParents poolTerm siblings childTests
  intro t n d two power R r C inputs
  have hd := (branch_count w two power).1
  obtain ⟨A,a⟩ := (branch_sparse_domain w ee back face sq miss turn t n d two power R r).2.2.2.2
  constructor
  · intro B ask
    rcases branch_pool_literal w ee face sq miss turn d hd R r B ask with yes|no|⟨U,u,hit⟩
    · exact ⟨fun F f => .inl (yes F (inputs F f)),A,a,fun F G f g _ =>
        ⟨fun _ => yes G (inputs G g),fun _ => yes F (inputs F f)⟩⟩
    · exact ⟨fun F f => .inr (no F (inputs F f)),A,a,fun F G f g _ =>
        ⟨fun p => (no F (inputs F f) p).elim,fun p => (no G (inputs G g) p).elim⟩⟩
    refine ⟨?_,U,u,fun F G f g eq =>
      (hit F (inputs F f)).trans (eq.trans (hit G (inputs G g)).symm)⟩
    intro F f
    have x := inputs F f
    rcases x.2 U u with y|n
    · exact .inl ((hit F x).mpr y)
    exact .inr (fun p => n ((hit F x).mp p))
  intro U u
  obtain ⟨m,step⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨V,_,_,_,v,_⟩ := (branch_pool_children w ee face sq miss turn d m hd step R).1 U u
  obtain ⟨j,_,read⟩ := (branch_pool_index w ee d m hd step R U u).2 V v
  exact ⟨fun F => F U,⟨m,raw m R,e,j,step,fun _ start _ _ _ => start,read⟩,fun _ _ => Iff.rfl⟩

#print axioms branch_pool_parents
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
