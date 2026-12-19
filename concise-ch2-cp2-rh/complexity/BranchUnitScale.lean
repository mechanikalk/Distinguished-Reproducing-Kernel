import BranchEdgeDepth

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

/-- All multiplicative positive readings give the identity on both
    actual contact tables, on every verified terminal table above
    either face and on both directions between them. -/
theorem branch_unit_scale (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (kk : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ F, respects F →
      equal (F (Links K)) Q ∧ equal (F (Links L)) Q ∧
      ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
        ∀ R T, (equal R (Links K) ∨ equal R (Links L)) → level d R T →
          equal (F T) Q ∧
          (∀ A, edge R T A → equal (F A) Q) ∧ (∀ B, edge T R B → equal (F B) Q) := by
  intro equal pos move respects stage level edge F law
  have unit := branch_read_unit w ee F law
  have k := branch_compact w face
  have l := views_congr (views_self Q) back
  have fq : equal (F (Links K)) Q := by
    have p := law.1 _ k
    have sq := law.2.2 _ _ k k
    have q := law.2.1 _ Q (views_product w.1 k k) (views_self Q) kk
    exact branch_positive_cancel w ee p.1 (views_self Q) p.2 ⟨e,ee⟩
      (fun i j => (sq i j).trans ((q i j).trans
        ((unit i j).trans (views_right_unit (views_self Q) i j).symm)))
  have fl : equal (F (Links L)) Q :=
    fun i j => (law.2.1 Q _ (views_self Q) l back i j).symm.trans (unit i j)
  refine ⟨fq,fl,?_⟩
  intro t n d two power R T choice lev
  have fr : equal (F R) Q := by
    rcases choice with a|a
    · exact fun i j => (law.2.1 R _ lev.1 k a i j).trans (fq i j)
    exact fun i j => (law.2.1 R _ lev.1 l a i j).trans (fl i j)
  have ft := ((branch_edge_depth w ee F law t n d two power R R T T lev lev).2.1).mp fr
  have blank {A B C : X → X → Prop} (s : SameViews Q A) (a : equal (F A) Q)
      (b : equal (F B) Q) (h : edge A B C) : equal (F C) Q := by
    have factor := (branch_edge_measure w ee F law).1 A B C s h
    have g := (law.1 A s).1
    exact branch_cancel_table w ee g factor.1 (views_self Q) (fun i j =>
      (factor.2 i j).trans ((b i j).trans ((a i j).symm.trans (views_right_unit g i j).symm)))
  obtain ⟨r,_,_,s,_⟩ := lev
  exact ⟨ft,fun _ => blank r fr ft,fun _ => blank s ft fr⟩

#print axioms branch_unit_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
