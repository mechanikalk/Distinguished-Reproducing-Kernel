import BranchCompare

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

/-- The two actual returns are comparable, even when their row
    representatives are distinct. The live case excludes a double sign. -/
theorem branch_root_test (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ R S T, SameViews Q R → root R S → root R T → equal S T ∨ ¬ equal S T := by
  intro equal root R S T r s t
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨a,ea,_⟩ := branch_scale w s.1
  obtain ⟨b,eb,_⟩ := branch_scale w t.1
  have aa := (branch_root_scale w ee r ex s.1 ea).mp s.2
  have bb := (branch_root_scale w ee r ex t.1 eb).mp t.2
  have test := branch_same_scale w s.1 t.1 ea eb
  rcases rr_square_split w aa bb with same|neg
  · exact .inl (test.mpr same)
  exact .inr (fun eq => (branch_action w ee s.1 ea).2.1 ((an_fixed w neg).mp (test.mp eq)))

/-- Agreement gives the original contact table. Exchange gives the
    other contact face. Reading a single cell distinguishes the two. -/
theorem branch_switch (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ R S T, SameViews Q R → root R S → root R T →
      (equal S T ∨ ¬ equal S T) ∧
      ∀ B, edge S T B →
        (B e e ↔ equal S T) ∧ (equal B (Links L) ↔ equal S T) ∧
        (equal B (Links K) ↔ ¬ equal S T) := by
  intro equal root edge R S T r s t
  have test := branch_root_test w ee R S T r s t
  refine ⟨test,?_⟩
  intro B h
  obtain ⟨x,_,live,ex,_⟩ := branch_lift w ee r
  have mx := branch_mixed w face r ex live s.1 s.2 t.1 t.2
  have k := branch_compact w face
  have rb : equal (ReadThrough Q R B) (ReadThrough Q S T) := by
    have eq := branch_product_congr (Q:=Q) s.2 (show equal B B from fun _ _ => Iff.rfl)
    have st := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) h.2
    exact fun i j => (eq i j).symm.trans ((views_associate s.1 s.1 h.1 w.1 i j).trans (st i j))
  have exchange : equal B (Links K) ↔ ¬ equal S T := by
    constructor
    · intro eq
      have prod := branch_product_congr (Q:=Q) (show equal R R from fun _ _ => Iff.rfl) eq
      exact mx.2.mp (fun i j => (rb i j).symm.trans (prod i j))
    intro no
    exact branch_cancel_table w ee r h.1 k (fun i j => (rb i j).trans (mx.2.mpr no i j))
  have same (st : equal S T) : equal B (Links L) := by
    have unit := branch_cancel_table w ee s.1 h.1 (views_self Q)
      (fun i j => (h.2 i j).trans ((st i j).symm.trans (views_right_unit s.1 i j).symm))
    exact fun i j => (unit i j).trans (back i j)
  have cell : B e e ↔ equal S T := by
    refine ⟨fun yes => test.resolve_right (fun no => miss ((exchange.mpr no e e).mp yes)),?_⟩
    exact fun st => (same st e e).mpr ((back e e).mp ee)
  exact ⟨cell,⟨fun eq => cell.mp ((eq e e).mpr ((back e e).mp ee)),same⟩,exchange⟩

#print axioms branch_root_test
#print axioms branch_switch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
