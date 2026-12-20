import BranchInquiryLower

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

/-- One common label on all inputs marking A is the
    row of the first factor on A's singleton. Requiring an
    empty result on failure separates every singleton from it. -/
theorem branch_inquiry_middle (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let unitRow := fun x (T : X → X → Prop) => ∀ u v, T u v ↔ Q x v
    let returnRow := fun W Y i j F T => ∀ x, matchAt W Y i j F x → unitRow x T
    let exactRow := fun d R W Y i j F T => returnRow W Y i j F T ∧ (¬ finds d R F → blank T)
    let answersAt := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∀ A, level d R A → ∃ T, ∀ F, C F → F A → agreeable L F T
    let misses := fun d R (C : ((X → X → Prop) → Prop) → Prop) L =>
      ∃ T, ∀ F, C F → ¬ finds d R F → agreeable L F T
    let apartOff := fun d R L =>
      ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
    let apartPoints := fun d R L =>
      ∀ A B, level d R A → level d R B → ∀ T,
        agreeable L (point A) T → agreeable L (point B) T → equal A B
    ∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
        answersAt d R C (exactRow d R W Y i j) ∧ misses d R C (exactRow d R W Y i j) ∧
        apartOff d R (exactRow d R W Y i j) ∧ apartPoints d R (returnRow W Y i j) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt matchAt agreeable unitRow returnRow exactRow
  intro answersAt misses apartOff apartPoints
  intro d R C W Y base inputs left right i j verdict
  have quiet (F : (X → X → Prop) → Prop) (f : C F) (no : ¬ finds d R F)
      (T : X → X → Prop) : returnRow W Y i j F T :=
    fun x m => (no ((verdict F f).mp ⟨x,m⟩)).elim
  refine ⟨?_,⟨fun _ _ => ¬ Q e e,?_⟩,?_,?_⟩
  · intro A a
    refine ⟨fun _ v => W (point A) i v,?_⟩
    intro F f p T eq
    have tie := (branch_trace_control w ee d R C W Y base inputs left right i j verdict F A f a p).1
    exact ⟨fun x m u v => (eq u v).symm.trans ((tie i v).trans (m.1 v)),
      fun no => (no ⟨A,a,p⟩).elim⟩
  · intro F f no T eq
    exact ⟨quiet F f no T,fun _ u v p => (eq u v).mpr p ee⟩
  · intro A a T zero one
    have no : ¬ finds d R off := by
      rintro ⟨_,_,bad⟩
      exact bad ee
    have absent := (zero T (fun _ _ => Iff.rfl)).2 no
    have c := base.2 A a
    have yes := (verdict _ c).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
    obtain ⟨x,m⟩ := yes
    obtain ⟨k,_,hit,_⟩ := branch_product_contact w ee _ _ (left.2 _ c) (right.2 _ c) i j ⟨x,m⟩
    exact absent e k (((one T (fun _ _ => Iff.rfl)).1 x m e k).mpr ((m.1 k).mp hit))
  intro A B a b T one two
  have ca := base.2 A a
  have cb := base.2 B b
  obtain ⟨x,m⟩ := (verdict _ ca).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  obtain ⟨y,l⟩ := (verdict _ cb).mpr ⟨B,b,fun _ _ => Iff.rfl⟩
  refine (branch_trace_match w ee d R C W Y base inputs left right i j verdict
    _ _ A B x y ca cb a b (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) m l).mp ?_
  exact fun k => (one T (fun _ _ => Iff.rfl) x m e k).symm.trans
    (two T (fun _ _ => Iff.rfl) y l e k)

#print axioms branch_inquiry_middle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
