import BranchSparseTarget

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

/-- The controlling parent of each cell can be fixed before any
    marks arrive. An ineligible target leaves the entry always blank.
    The index supplies a parent also in this case. -/
theorem branch_sparse_cells (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ lift, orients lift →
        (∀ i j, ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
          (F A ↔ G A) → (stream d R lift F i j ↔ stream d R lift G i j)) ∧
        cells d R (stream d R lift) := by
  intro equal move stage level stable binary cells root orients stream
  intro t n d two power R r lift up
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨B,b⟩ := full o (rc_null am_refl) od
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have each (i j : X) : ∃ A, level d R A ∧ ∀ F G, binary d R F → binary d R G →
      (F A ↔ G A) → (stream d R lift F i j ↔ stream d R lift G i j) := by
    have law := branch_sparse_target w ee back face sq miss d m hd dd R lift up i j
    rcases (branch_query_test w ee back face sq miss m (branch_add w hd hd dd)
        R Q r (views_self Q) i j).1 with yes|no
    · refine ⟨_,((branch_project w d m hd dd R _).mp yes).2,?_⟩
      intro F G f g h
      refine (law F f.1).trans (Iff.trans ?_ (law G g.1).symm)
      exact ⟨fun p => ⟨p.1,p.2.1,h.mp p.2.2⟩,fun p => ⟨p.1,p.2.1,h.mpr p.2.2⟩⟩
    refine ⟨B,(onto B).mpr ⟨o,b⟩,?_⟩
    intro F G f g _
    exact ⟨fun p => (no ((law F f.1).mp p).1).elim,fun p => (no ((law G g.1).mp p).1).elim⟩
  refine ⟨each,?_⟩
  intro F f i j
  obtain ⟨A,a,dep⟩ := each i j
  exact ⟨A,a,fun G g => dep F G f g⟩

#print axioms branch_sparse_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
