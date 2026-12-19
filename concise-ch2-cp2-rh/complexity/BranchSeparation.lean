import BranchPositiveProduct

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

/-- When the input is symmetric, reversing any witness verifies the
    same input again. -/
theorem branch_reverse_root (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (sym : ∀ i j, R i j ↔ R j i)
    (s : SameViews Q T) (root : ∀ i j, ReadThrough Q T T i j ↔ R i j) :
    let U := fun i j => T j i
    SameViews Q U ∧ ∀ i j, ReadThrough Q U U i j ↔ R i j := by
  intro U
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨a,ea,_⟩ := branch_scale w s
  have aa := (branch_root_scale w ee r ex s ea).mp root
  obtain ⟨b,_,ab,_⟩ := am_star_total w (ad_axis w aa)
  obtain ⟨u,eb⟩ := branch_transpose w s ea ab
  have bb := rr_square_star w aa ab ((branch_symmetric w ee r ex).mp sym)
  exact ⟨u,(branch_root_scale w ee r ex u eb).mpr bb⟩

/-- On symmetric inputs, a test unchanged by exchange can select
    exactly one verified table precisely when a diagonal contact exists.
    Quantify over all such predicates, with no assumption of decidability. -/
theorem branch_separation (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let separates := fun R =>
      ∃ A : (X → X → Prop) → Prop,
        (∀ T U, (∀ i j, T i j ↔ U j i) → (A T ↔ A U)) ∧
        ∃ T, root R T ∧ A T ∧ ∀ U, root R U → A U → ∀ i j, T i j ↔ U i j
    ∀ R, SameViews Q R → fixed R →
      (separates R ↔ hit R) ∧
      ∀ T, root R T → root R (fun i j => T j i) ∧ (fixed T ↔ hit R) := by
  intro root fixed hit separates R r sym
  have flip (T : X → X → Prop) (h : root R T) :
      root R (fun i j => T j i) ∧ (fixed T ↔ hit R) :=
    ⟨branch_reverse_root w ee r sym h.1 h.2,branch_next_symmetry w ee r h.1 h.2⟩
  refine ⟨⟨?_,?_⟩,flip⟩
  · rintro ⟨A,invariant,T,h,pick,only⟩
    obtain ⟨tr,test⟩ := flip T h
    have accept := (invariant T (fun i j => T j i) (fun _ _ => Iff.rfl)).mp pick
    exact test.mp (only _ tr accept)
  intro yes
  obtain ⟨_,T,s,h,tt,only⟩ := branch_continue w ee r yes
  refine ⟨hit,?_,T,⟨s,tt⟩,h,fun _ u => (only _ u.1 u.2).mp⟩
  intro A B rev
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(rev z z).mp hz⟩
  rintro ⟨z,hz⟩
  exact ⟨z,(rev z z).mpr hz⟩

#print axioms branch_reverse_root
#print axioms branch_separation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
