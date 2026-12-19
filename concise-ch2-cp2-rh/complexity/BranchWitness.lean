import BranchExamplesTree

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

/-- A positive answer at any specified entry recovers the terminal
    as an entire level set of the pairing. Conversely the unit row
    alone contains enough questions to represent every terminal. -/
theorem branch_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fold := fun d R i j c =>
      ∀ H : X → (X → X → Prop) → X → Prop,
        (∀ k A b, SameRow Q k e → SameViews Q A →
          ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
        (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T →
          H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
        H d R c
    let table := fun p i j => ap_value Q e o i j p
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        (∀ i j p, ap_value Q e o i j p → (fold d R i j e ↔ level d R (table p))) ∧
        (∀ U, level d R U ↔
          ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ equal U (table p)) ∧
        ∀ P : (X → X → Prop) → Prop,
          (∀ U V, equal U V → (P U ↔ P V)) →
          (finds d R P ↔ ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ P (table p)) := by
  intro equal move stage level root finds fold table t n d two power R r
  have rule := branch_fold w ee supply t n d two power R r
  have change {U V : X → X → Prop} (u : level d R U) (eq : equal U V) : level d R V := by
    obtain ⟨s,x,ex,h,a,ea,ax⟩ := u
    exact ⟨s,x,ex,views_congr h eq,a,fun j => (eq e j).symm.trans (ea j),ax⟩
  have read (i j p : X) (ij : ap_value Q e o i j p) :
      fold d R i j e ↔ level d R (table p) := by
    constructor
    · intro yes
      have hit := ((rule i j).1 e).mp yes
      obtain ⟨U,u,cell⟩ := (hit.resolve_right (fun no => am_one_live w no.2)).1
      refine change u ?_
      obtain ⟨_,_,_,h,_⟩ := u
      obtain ⟨_,b,v,_,_,row,_⟩ := branch_level w ee h cell
      have bp := ap_unique w v ij
      intro x y
      exact (row x y).trans ⟨fun z => ap_compat w z am_refl am_refl bp,
        fun z => ap_compat w z am_refl am_refl (am_rev bp)⟩
    exact fun u => ((rule i j).1 e).mpr (.inl ⟨⟨table p,u,ij⟩,am_refl⟩)
  have cover (U : X → X → Prop) : level d R U ↔
      ∃ j p, ap_value Q e o e j p ∧ fold d R e j e ∧ equal U (table p) := by
    constructor
    · intro u
      have live : SameViews Q U := by
        obtain ⟨_,_,_,h,_⟩ := u
        exact h
      obtain ⟨j,hit⟩ := (branch_identify w ee live).1
      obtain ⟨_,p,ij,_,_,row,_⟩ := branch_level w ee live hit
      exact ⟨j,p,ij,(read e j p ij).mpr (change u row),row⟩
    rintro ⟨j,p,ij,yes,eq⟩
    exact change ((read e j p ij).mp yes) (fun x y => (eq x y).symm)
  refine ⟨read,cover,?_⟩
  intro P stable
  constructor
  · rintro ⟨U,u,test⟩
    obtain ⟨j,p,ij,yes,eq⟩ := (cover U).mp u
    exact ⟨j,p,ij,yes,(stable U (table p) eq).mp test⟩
  rintro ⟨j,p,ij,yes,test⟩
  exact ⟨table p,(read e j p ij).mp yes,test⟩

#print axioms branch_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
