import BranchCompareInputs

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

/-- The same contact can be read at the unit and after pairing
    and crossing back. The two readings use one common input. -/
theorem branch_paired_unit (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∃ W, supplied d R W ∧ cells d R W ∧
        ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    ∀ d R B, (∀ F, binary d R F → B F ∨ ¬ B F) →
      (viaTable d R B ↔ viaPair d R B) ∧
      (∀ U, SameViews Q U → SameViews Q (paired U) ∧
        equal (cross (paired U)) (ReadThrough Q U U) ∧
        (cross (paired U) e e ↔ query Q e e U)) := by
  intro equal move stage level stable binary blank named query cells supplied viaTable
  intro opposite cross paired viaPair d R B dec
  have law (U : X → X → Prop) (v : SameViews Q U) : SameViews Q (paired U) ∧
      equal (cross (paired U)) (ReadThrough Q U U) ∧
      (cross (paired U) e e ↔ query Q e e U) := by
    obtain ⟨live,_,eq,_⟩ := branch_paired_reading w ee back face sq miss _ v
    have pin := (branch_target_cover w ee back face sq miss _ (views_product w.1 v v)).2 e
    have via := (branch_query w ee back face sq miss Q (views_self Q) e e).2.2 _ v
    exact ⟨live,eq,(eq e e).trans (via.trans pin.symm).symm⟩
  obtain ⟨whole,unit⟩ := branch_table_read w ee back face sq miss d R B dec
  refine ⟨(whole.trans unit).trans ?_,law⟩
  constructor
  · rintro ⟨W,each,run⟩
    refine ⟨W,each,?_⟩
    intro F f
    obtain ⟨v,hit⟩ := run F f
    exact ⟨v,(law _ v).2.2.trans hit⟩
  rintro ⟨W,each,run⟩
  refine ⟨W,each,?_⟩
  intro F f
  obtain ⟨v,hit⟩ := run F f
  exact ⟨v,(law _ v).2.2.symm.trans hit⟩

#print axioms branch_paired_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
