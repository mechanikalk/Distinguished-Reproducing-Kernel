import BranchSubtree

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

/-- Use the actual contact at the unit as the positive answer. Only
    the recovered origin and unit occur, without a preferred child. -/
theorem branch_relative (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let compare := fun d R U V B =>
      SameViews Q B ∧ level d (ReadThrough Q R B) (ReadThrough Q U V)
    let bit := fun (B : X → X → Prop) b =>
      (B e e ∧ SameRow Q b e) ∨ (¬ B e e ∧ SameRow Q b o)
    ∀ t, IntrinsicSum Q e e t → ∀ d R S T U V, SameViews Q R → root R S → root R T →
      level d S U → level d T V →
      ∃ B b, compare d R U V B ∧ bit B b ∧ rc_count Q e o b ∧ ro_less Q e o b t ∧
        (∀ C, compare d R U V C ↔ equal B C) ∧
        (∀ c, bit B c ↔ SameRow Q b c) ∧
        (B e e ↔ equal S T) ∧
        (SameRow Q b e ↔ equal S T) ∧ (SameRow Q b o ↔ ¬ equal S T) ∧
        (equal B (Links L) ↔ equal S T) ∧ (equal B (Links K) ↔ ¬ equal S T) := by
  intro equal move stage level root compare bit t two d R S T U V r s h u v
  obtain ⟨B,edge,only⟩ := (branch_edge w ee).1 S T s.1 h.1
  have cmp := branch_compare w ee d R S T U V r s h u v
  have unique (C : X → X → Prop) : compare d R U V C ↔ equal B C :=
    (cmp C).trans (only C)
  obtain ⟨test,read⟩ := branch_switch w ee back face miss R S T r s h
  obtain ⟨cell,left,right⟩ := read B edge
  obtain ⟨nz,counts⟩ := branch_binary w two
  rcases test with same|diff
  · have yes := cell.mpr same
    obtain ⟨he,lt⟩ := (counts e).mpr (.inr am_refl)
    refine ⟨B,e,(cmp B).mpr edge,.inl ⟨yes,am_refl⟩,he,lt,unique,?_,cell,
      ⟨fun _ => same,fun _ => am_refl⟩,⟨fun z => (nz z).elim,fun no => (no same).elim⟩,left,right⟩
    intro c
    exact ⟨fun p => am_rev (p.resolve_right (fun no => no.1 yes)).2,
      fun ec => .inl ⟨yes,am_rev ec⟩⟩
  have no : ¬ B e e := fun y => diff (cell.mp y)
  obtain ⟨ho,lt⟩ := (counts o).mpr (.inl am_refl)
  refine ⟨B,o,(cmp B).mpr edge,.inr ⟨no,am_refl⟩,ho,lt,unique,?_,cell,
    ⟨fun z => (nz (am_rev z)).elim,fun yes => (diff yes).elim⟩,
    ⟨fun _ => diff,fun _ => am_refl⟩,left,right⟩
  intro c
  exact ⟨fun p => am_rev (p.resolve_left (fun y => no y.1)).2,
    fun oc => .inr ⟨no,am_rev oc⟩⟩

/-- The relative answers compose. Compare through any third leaf of
    the same depth, using its very same first branch on both sides. -/
theorem branch_relative_join (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let compare := fun d R U V B =>
      SameViews Q B ∧ level d (ReadThrough Q R B) (ReadThrough Q U V)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R U V W A B, level m R U → level m R V → level m R W →
        compare d R U V A → compare d R V W B →
        compare d R U W (ReadThrough Q A B) := by
  intro move stage level compare d m hd dd R U V W A B u v z a b
  have front := branch_front w ee hd dd R u.1
  obtain ⟨S,s,su⟩ := (front U).mp u
  obtain ⟨T,t,tv⟩ := (front V).mp v
  obtain ⟨H,h,hw⟩ := (front W).mp z
  have st := (branch_compare w ee d R S T U V u.1 s t su tv A).mp a
  have th := (branch_compare w ee d R T H V W u.1 t h tv hw B).mp b
  have sh := (branch_edge w ee).2.1 S T H A B s.1 st th
  exact (branch_compare w ee d R S H U W u.1 s h su hw _).mpr sh

#print axioms branch_relative
#print axioms branch_relative_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
