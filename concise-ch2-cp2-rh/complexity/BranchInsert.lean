import BranchDepthOrder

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

/-- Extend the interval by one row. Every name of that row indexes
    every table agreeing with the newly included table. -/
theorem branch_insert (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d p, rc_count Q e o d → IntrinsicSum Q d e p →
      ∀ F, indexed d F → ∀ A, (∀ U, F U → ¬ equal A U) →
        indexed p (fun U => F U ∨ equal A U) := by
  intro equal indexed d p hd step F
  rintro ⟨I,full,onto,faith⟩ A apart
  let J := fun i U => I i U ∨ SameRow Q i d ∧ equal A U
  have dp := roc_next w step
  have mixed {i j : X} {U V : X → X → Prop}
      (u : I i U) (jd : SameRow Q j d) (av : equal A V) :
      ¬ SameRow Q i j ∧ ¬ equal U V :=
    ⟨fun ij => ro_strict w (faith i U u).2.1 (am_trans ij jd),
      fun uv => apart U ((onto U).mpr ⟨i,u⟩) (fun x y => (av x y).trans (uv x y).symm)⟩
  refine ⟨J,?_,?_,?_⟩
  · intro i hi lt
    rcases branch_cut_successor w hd step hi lt with low|id
    · obtain ⟨U,u⟩ := full i hi low
      exact ⟨U,.inl u⟩
    exact ⟨A,.inr ⟨id,fun _ _ => Iff.rfl⟩⟩
  · intro U
    constructor
    · rintro (f|au)
      · obtain ⟨i,u⟩ := (onto U).mp f
        exact ⟨i,.inl u⟩
      exact ⟨d,.inr ⟨am_refl,au⟩⟩
    rintro ⟨i,u|⟨_,au⟩⟩
    · exact .inl ((onto U).mpr ⟨i,u⟩)
    exact .inr au
  rintro i U (u|⟨id,au⟩)
  · obtain ⟨hi,low,cmp⟩ := faith i U u
    refine ⟨hi,ro_trans w low dp,?_⟩
    rintro j V (v|⟨jd,av⟩)
    · exact cmp j V v
    have bad := mixed u jd av
    exact ⟨fun ij => (bad.1 ij).elim,fun uv => (bad.2 uv).elim⟩
  refine ⟨branch_count_row w hd (am_rev id),ro_lt_rows w dp (am_rev id) am_refl,?_⟩
  rintro j V (v|⟨jd,av⟩)
  · have bad := mixed v id au
    exact ⟨fun ij => (bad.1 (am_rev ij)).elim,fun uv => (bad.2 (fun x y => (uv x y).symm)).elim⟩
  exact ⟨fun _ x y => (au x y).symm.trans (av x y),fun _ => am_trans id (am_rev jd)⟩

#print axioms branch_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
