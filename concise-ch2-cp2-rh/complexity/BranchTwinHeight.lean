import BranchTwinTotal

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

/-- On all represented sources, a cell can distinguish membership in
    a given level exactly at the height of that level. -/
theorem branch_twin_height (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ h,
        (∃ J i j, twinSteps h J ∧ ∀ A B, represents A B → (J B i j ↔ level d R A)) ↔
          SameRow Q h n := by
  intro equal move stage level blank root gate twin represents twinSteps
  intro t n d two power R r h
  have chain := branch_twin_chain w ee face sq miss turn t two h
  constructor
  · rintro ⟨J,i,j,path,read⟩
    have hh := (branch_twin_steps Q e o K h).mpr ⟨J,path⟩
    obtain ⟨b,_,count,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
    obtain ⟨W,route,normal⟩ := (branch_source_normal w ee t h b two count).2
    obtain ⟨x,y,cell⟩ := (branch_twin_cells w ee face sq miss turn i j).2
    refine ((branch_source_height w ee t n d two power R r).2 h).mp
      ⟨W,x,y,route,(branch_source_sign w ee t n d two power R r h W route x y).mpr ?_⟩
    intro A a
    obtain ⟨B,rep,_⟩ := (branch_twin_total w ee face sq miss turn A).mp a
    exact (normal A a x y).trans ((cell _ _ (chain J path A B rep)).symm.trans (read A B rep))
  intro hn
  have size := rpow_move w power am_refl (am_rev hn) am_refl
  obtain ⟨J,path⟩ := (branch_twin_steps Q e o K h).mp (rpow_count size)
  obtain ⟨k,_,_,law⟩ := branch_source_axis w ee R r
  obtain ⟨x,y,cell⟩ := (branch_twin_cells w ee face sq miss turn e k).1
  exact ⟨J,x,y,path,fun A B rep => (cell _ _ (chain J path A B rep)).symm.trans
    (law t h d size A)⟩

#print axioms branch_twin_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
