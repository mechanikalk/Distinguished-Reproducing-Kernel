import BranchTraceSharp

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

/-- The middle name always supplies a parent, whereas the
    final product alone does so exactly when there is at most
    one eligible parent. -/
theorem branch_trace_loss (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let getMarked := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, C F → finds d R F → ∀ T, equal (W F) T → level d R (get T) ∧ F (get T)
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    let matched := fun (C : ((X → X → Prop) → Prop) → Prop) W Y i j x =>
      ∃ F, C F ∧ matchAt W Y i j F x
    let indexedRows := fun d (H : X → Prop) =>
      ∃ I : X → X → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ x, I i x) ∧
        (∀ x, H x ↔ ∃ i, I i x) ∧
        ∀ i x, I i x → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j y, I j y → (SameRow Q i j ↔ SameRow Q x y)
    let recoverAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) W Y i j =>
      ∃ get : X → X → X → Prop, ∀ F, C F → ∀ x, matchAt W Y i j F x →
        ∀ y, SameRow Q x y → level d R (get y) ∧ F (get y)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W Y, basic d R C → (∀ F, C F → binary d R F) →
        takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
          indexedRows d (matched C W Y i j) ∧ recoverAt d R C W Y i j ∧
          (getMarked d R C (fun F => ReadThrough Q (W F) (Y F)) ↔ ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes getMarked productAt matchAt matched indexedRows recoverAt
  intro t n d two power R r C W Y base inputs left right i j verdict
  refine ⟨branch_trace_count w ee t n d two power R r C W Y base inputs left right i j verdict,
    branch_trace_recover w ee d R C W Y base inputs left right i j verdict,?_⟩
  have idx := branch_index_level w ee t n d two power R r
  have hd := (branch_power_cancel w two power).1
  have small := branch_sparse_index w d (level d R) hd idx
  constructor
  · rintro ⟨get,use⟩
    refine small.mp ?_
    intro A B a b
    have ca := base.2 A a
    have cb := base.2 B b
    have x : finds d R (point A) := ⟨A,a,fun _ _ => Iff.rfl⟩
    have y : finds d R (point B) := ⟨B,b,fun _ _ => Iff.rfl⟩
    have same := (branch_trace_factors w ee d R C W Y left right i j verdict _ _ ca cb x y).2.2.1
    have first := (use _ ca x _ same).2
    have second := (use _ cb y (ReadThrough Q (W (point B)) (Y (point B))) (fun _ _ => Iff.rfl)).2
    exact fun u v => (first u v).trans (second u v).symm
  intro low
  obtain ⟨I,full,onto,_⟩ := idx
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,(branch_count w two power).2.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨A,p⟩ := full o (rc_null am_refl) od
  have a := (onto A).mpr ⟨o,p⟩
  refine ⟨fun _ => A,?_⟩
  rintro F f ⟨B,b,x⟩ _ _
  exact ⟨a,((inputs F f).1 B A (small.mpr low B A b a)).mp x⟩

#print axioms branch_trace_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
