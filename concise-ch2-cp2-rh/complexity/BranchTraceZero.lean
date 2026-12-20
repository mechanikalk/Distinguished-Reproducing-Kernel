import BranchTraceLoss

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

/-- A direct entry without the product can suffice only on
    the one-parent level. The original unit contact supplies the
    converse there. -/
theorem branch_trace_zero (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let directCell := fun d R C =>
      ∃ W i j, takes d R C W ∧ ∀ F, C F → (W F i j ↔ finds d R F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        (directCell d R C ↔ ¬ ro_less Q e o e d) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes directCell
  intro t n d two power R r C base inputs
  have idx := branch_index_level w ee t n d two power R r
  have hd := (branch_power_cancel w two power).1
  have small := branch_sparse_index w d (level d R) hd idx
  constructor
  · rintro ⟨W,i,j,ok,verdict⟩
    obtain ⟨U,u,read⟩ := ok.1 off base.1 i j
    have all (A : X → X → Prop) (a : level d R A) : equal A U := by
      have c := base.2 A a
      refine ((inputs _ c).2 U u).resolve_right ?_
      intro no
      have same := read _ c ⟨fun p => (p ee).elim,fun p => (no p).elim⟩
      have z := (verdict _ c).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
      obtain ⟨_,_,bad⟩ := (verdict _ base.1).mp (same.mpr z)
      exact bad ee
    exact small.mp (fun A B a b i j => (all A a i j).trans (all B b i j).symm)
  intro low
  obtain ⟨I,full,onto,_⟩ := idx
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,(branch_count w two power).2.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨A,p⟩ := full o (rc_null am_refl) od
  have a := (onto A).mpr ⟨o,p⟩
  refine ⟨fun F i j => F A ∧ Q i j,e,e,⟨?_,?_⟩,?_⟩
  · intro F _ i j
    exact ⟨A,a,fun G _ eq =>
      ⟨fun y => ⟨eq.mp y.1,y.2⟩,fun y => ⟨eq.mpr y.1,y.2⟩⟩⟩
  · intro F f
    rcases (inputs F f).2 A a with hit|no
    · exact .inl (views_congr (views_self Q) (fun _ _ => ⟨fun x => ⟨hit,x⟩,fun x => x.2⟩))
    exact .inr (fun _ _ x => no x.1)
  intro F f
  refine ⟨fun z => ⟨A,a,z.1⟩,?_⟩
  rintro ⟨B,b,x⟩
  exact ⟨((inputs F f).1 B A (small.mpr low B A b a)).mp x,ee⟩

#print axioms branch_trace_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
