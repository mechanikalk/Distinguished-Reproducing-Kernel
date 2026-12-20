import BranchSparseCells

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

/-- On a domain containing the empty input and every singleton,
    separating the empty input from each singleton forces sparsity.
    When the empty output is blank, its test at a positive singleton
    entry also identifies the parent of that singleton. -/
theorem branch_sparse_block (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    ∀ d R C W, basic d R C → (∀ F, C F → binary d R F) →
      (∀ F, C F → named (W F)) → localCells d R C W → seesPoints d R W →
      ∀ F, C F → sparse d R F := by
  intro equal move stage level stable binary off blank named point sparse basic localCells seesPoints
  intro d R C W base inputs form cells sees
  have control (G : (X → X → Prop) → Prop) (g : C G) (v : SameViews Q (W G)) :
      ∃ U, level d R U ∧ ∀ H, C H → (G U ↔ H U) → equal (W G) (W H) := by
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee v
    obtain ⟨U,u,read⟩ := cells G g e j
    refine ⟨U,u,?_⟩
    intro H h same
    have entry := (read H h same).mp hit
    rcases form H h with live|empty
    · exact (pin e j hit _ live).mp entry
    exact (empty e j entry).elim
  rcases form off base.1 with live|empty
  · obtain ⟨U,u,read⟩ := control off base.1 live
    have all (A : X → X → Prop) (a : level d R A) : equal A U := by
      refine ((branch_table_test w ee d R A a).2 U u).resolve_right ?_
      intro no
      exact sees A a (read _ (base.2 A a) ⟨fun h => (h ee).elim,fun h => (no h).elim⟩)
    exact fun _ _ A B a b _ _ i j => (all A a i j).trans (all B b i j).symm
  have live (A : X → X → Prop) (a : level d R A) : SameViews Q (W (point A)) := by
    refine (form _ (base.2 A a)).resolve_right ?_
    intro gone
    exact sees A a (fun i j => ⟨fun h => (empty i j h).elim,fun h => (gone i j h).elim⟩)
  have separate (A B : X → X → Prop) (a : level d R A) (b : level d R B)
      (same : equal (W (point A)) (W (point B))) : equal A B := by
    obtain ⟨j,hit⟩ := (branch_identify w ee (live A a)).1
    obtain ⟨U,u,read⟩ := cells off base.1 e j
    have pin (D : X → X → Prop) (l : level d R D) (p : W (point D) e j) : equal D U := by
      refine ((branch_table_test w ee d R D l).2 U u).resolve_right ?_
      intro no
      exact empty e j ((read _ (base.2 D l) ⟨fun h => (h ee).elim,fun h => (no h).elim⟩).mpr p)
    exact fun i k => (pin A a hit i k).trans (pin B b ((same e j).mp hit) i k).symm
  intro F f
  have agrees (A : X → X → Prop) (a : level d R A) (hit : F A) :
      equal (W (point A)) (W F) := by
    obtain ⟨U,u,read⟩ := control _ (base.2 A a) (live A a)
    rcases (branch_table_test w ee d R A a).2 U u with eq|no
    · exact read F f ⟨fun _ => ((inputs F f).1 A U eq).mp hit,fun _ => eq⟩
    have bad := read off base.1 ⟨fun h => (no h).elim,fun h => (h ee).elim⟩
    exact (sees A a (fun i j => (bad i j).symm)).elim
  intro A B a b x y
  exact separate A B a b (fun i j => (agrees A a x i j).trans (agrees B b y i j).symm)

#print axioms branch_sparse_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
