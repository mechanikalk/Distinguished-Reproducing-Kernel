import BranchPoolUndo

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

/-- The reverse trip restores the entire input
    precisely when the two roots share every mark. Compare
    actual tables, with no choice of their representatives. -/
theorem branch_pool_symmetry (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let square := fun A => ReadThrough Q A A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
    let invariantMarks := fun m R (F : (X → X → Prop) → Prop) A =>
      ∀ U, level m R U → (F U ↔ F (ReadThrough Q U A))
    ∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R F, binary m R F →
        equal (H (raw m R F)) (raw d R (lowerMarks F)) ∧
        (equal (bothChildren m R (lowerMarks F)) (raw m R F) ↔ invariantMarks m R F (Links K)) := by
  intro equal move stage level stable binary root square raw siblings
  intro bothChildren mergedTables respectsPools lowerMarks invariantMarks
  intro H rule d m hd step R F f
  have hm := branch_add w hd hd step
  obtain ⟨l,twice⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨_,supply⟩ := branch_root_choice w ee back face sq miss turn
  have lower := (supply d m hd step R F f).1
  have g := ((branch_pool_children w ee face sq miss turn d m hd step R).2 _ lower).1
  have agree := (branch_pool_preserve w ee face sq miss turn m l hm twice R _ _ g f).2
  have law := branch_erasure w ee back face sq miss d m hd step R F f.1
  refine ⟨branch_pool_lower w H rule d m hd step R F _ (fun _ _ => Iff.rfl),agree.trans ?_⟩
  exact ⟨fun p => law.mpr (fun U u => (p U u).symm),
    fun p U u => (law.mp p U u).symm⟩

#print axioms branch_pool_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
