import BranchTraceEmpty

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

/-- The original tree of parent choices already constructs a
    product whose unit entry reports emptiness. Its negation reports
    existence and the same tree selects a parent on success. -/
theorem branch_trace_dual (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let flip := fun (A : X → X → Prop) i j => A j i
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let walk := fun t n d R M Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
          P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B C V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          P i k S B V J → P i k T C W L →
          P j l A (fun F => ReadThrough Q (B F) (C F))
            (fun F => choose (query Q e e (B F)) (W F) (V F))
            (fun F U => level k S U ∨
              (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
        P n d R M Y H
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    let signalsEmpty := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (W F i j ↔ ¬ finds d R F)
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧
        ∀ C, (∀ F, C F → binary d R F) →
          productLayers d R C n M ∧ signalsEmpty d R C M e e ∧
          (∀ F, C F → (¬ M F e e ↔ finds d R F)) ∧ readsExistence d R C M e e := by
  intro equal move stage level stable binary sameOn finds query blank
  intro named root localCells takes flip marks choose walk productLayers signalsEmpty
  intro chooses readsExistence
  intro t n d two power R r
  obtain ⟨M,Y,H,tree⟩ := branch_walk w ee face sq miss turn t n d two power R r
  have seen := branch_walk_reads w ee back face sq miss t two n d R M Y H tree
  have tags := (branch_walk_product w ee t two n d R M Y H tree).2.2
  refine ⟨M,Y,H,tree,branch_follow w ee n d R Y H seen,?_⟩
  intro C inputs
  have read (F : (X → X → Prop) → Prop) (f : C F) := (tags.1 F (inputs F f)).2
  refine ⟨branch_trace_walk w ee t n d R M Y H tree C inputs,?_,fun F f => (read F f).symm,?_⟩
  · intro F f
    refine ⟨fun p x => (read F f).mp x p,?_⟩
    intro no
    obtain ⟨i,_,mark⟩ := (tags.1 F (inputs F f)).1
    have cell := ((branch_marks w ee t two).2.2.1 i _ mark).2.2.1
    exact cell.mpr ((branch_row_cases w i o).resolve_right
      (fun ne => no ((read F f).mpr (fun p => ne (cell.mp p)))))
  intro F G f g same
  exact (read F f).trans (Iff.trans
    ⟨fun no h => no (same.mpr h),fun no h => no (same.mp h)⟩ (read G g).symm)

#print axioms branch_trace_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
