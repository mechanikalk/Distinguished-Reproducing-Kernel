import BranchTraceControl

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

/-- Two singletons giving the same factors would pass on
    the empty input. Each of the two positive contacts in the
    product would already hold there. -/
theorem branch_trace_points (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    ∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
        separatesPoints d R W ∧ separatesPoints d R Y := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes separatesPoints productAt
  intro d R C W Y base inputs left right i j verdict
  have test (A B : X → X → Prop) (a : level d R A) (b : level d R B) :
      (equal (W (point A)) (W (point B)) ↔ equal (Y (point A)) (Y (point B))) ∧
      (equal (W (point A)) (W (point B)) → equal (Y (point A)) (Y (point B)) → equal A B) := by
    have ca := base.2 A a
    have cb := base.2 B b
    have pa : finds d R (point A) := ⟨A,a,fun _ _ => Iff.rfl⟩
    have pb : finds d R (point B) := ⟨B,b,fun _ _ => Iff.rfl⟩
    refine ⟨(branch_trace_factors w ee d R C W Y left right i j verdict _ _ ca cb pa pb).2.2.2,?_⟩
    intro l r
    refine ((inputs _ ca).2 B b).resolve_right ?_
    intro apart
    have common (Z : ((X → X → Prop) → Prop) → X → X → Prop)
        (ok : takes d R C Z) (u v : X) (ha : Z (point A) u v) (hb : Z (point B) u v) :
        Z off u v := by
      obtain ⟨D,z,read⟩ := ok.1 off base.1 u v
      rcases (inputs _ ca).2 D z with ad|no
      · refine (read _ cb ⟨fun p => (p ee).elim,?_⟩).mpr hb
        intro bd
        exact (apart (fun x y => (ad x y).trans (bd x y).symm)).elim
      exact (read _ ca ⟨fun p => (p ee).elim,fun p => (no p).elim⟩).mpr ha
    obtain ⟨k,z,p,q,step⟩ := branch_product_contact w ee _ _ (left.2 _ ca) (right.2 _ ca)
      i j ((verdict _ ca).mpr pa)
    obtain ⟨_,_,no⟩ := (verdict off base.1).mp (step _ _ (left.2 _ base.1)
      (common W left i k p ((l i k).mp p)) (common Y right z j q ((r z j).mp q)))
    exact no ee
  exact ⟨fun A B a b eq => (test A B a b).2 eq ((test A B a b).1.mp eq),
    fun A B a b eq => (test A B a b).2 ((test A B a b).1.mpr eq) eq⟩

#print axioms branch_trace_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
