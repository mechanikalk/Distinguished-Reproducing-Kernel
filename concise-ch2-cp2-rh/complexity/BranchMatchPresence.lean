import BranchMatchLiteral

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

/-- The same two fixed products supply both signs of
    the presence test on every copied input. No filtering or
    dependence on the location of a positive mark is needed. -/
theorem branch_match_presence (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let matchTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        P (fun _ => SameRow Q) → P (fun _ => Contact.A Q) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let matchTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ matchTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        matchTests d R (fun F => ¬ finds d R F) ∧ matchTests d R (finds d R) := by
  intro equal move stage level stable binary finds blank named raw
  intro flip siblings matchTerm matchTests
  intro t n d two power R r
  obtain ⟨m,step⟩ := (an_group w).reversible.toProbeSum.total d d
  have lifted := (branch_pool_children w ee face sq miss turn d m (branch_count w two power).1 step R).2
  let G := fun F => ReadThrough Q (raw m R F) (SameRow Q)
  refine ⟨⟨m,G,e,o,step,fun _ start _ row _ _ prod => prod _ _ start row,?_⟩,
    m,(fun F => ReadThrough Q (G F) (SameRow Q)),e,o,step,
    fun _ start _ row _ _ prod => prod _ _ (prod _ _ start row) row,?_⟩
  · intro F f
    have down := (lifted F f).2.1
    exact (branch_match_signal w ee m R (siblings F)).1.trans
      ⟨fun p x => p (down.mpr x),fun p x => p (down.mp x)⟩
  intro F f
  have thin := (lifted F f).2.2
  refine (branch_match_signal w ee m R (siblings F)).2.trans ⟨?_,fun p x => thin.mp x p⟩
  intro no
  obtain ⟨pick,law⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  obtain ⟨a,hit,_⟩ := law R F r f
  rcases f.2 _ a with yes|miss
  · exact hit.mp yes
  exact (no (thin.mpr (fun p => miss (hit.mpr p)))).elim

#print axioms branch_match_presence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
