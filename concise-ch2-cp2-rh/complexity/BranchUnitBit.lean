import BranchEmptyFixed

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

/-- The unit table and the first doubling mark encode the two answers.
    The original return at the unit recovers the encoded proposition. -/
theorem branch_unit_bit (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    ∃ D, SameViews Q D ∧ ∀ b : Prop, b ∨ ¬ b →
      SameViews Q (choose b Q D) ∧ (query Q e e (choose b Q D) ↔ b) ∧
      ∀ c : Prop, c ∨ ¬ c → (equal (choose b Q D) (choose c Q D) ↔ (b ↔ c)) := by
  intro equal query choose
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,⟨D,mark⟩,test,_⟩ := branch_marks w ee t two
  have bit := test e D mark
  have no : ¬ ReadThrough Q D D e e :=
    fun p => am_one_live w (bit.2.2.1.mp (bit.2.2.2.1.mp p))
  have q := views_self Q
  have run (b : Prop) (h : b ∨ ¬ b) : SameViews Q (choose b Q D) ∧
      (ReadThrough Q (choose b Q D) (choose b Q D) e e ↔ b) := by
    have gate := branch_gate X b b Q D Q D
    rcases h with yes|off
    · have eq := gate.1 yes
      have hit := (views_right_unit q e e).mpr ee
      exact ⟨views_congr q (fun i j => (eq i j).symm),
        fun _ => yes,fun _ => (branch_product_congr (Q:=Q) eq eq e e).mpr hit⟩
    have eq := gate.2.1 off
    exact ⟨views_congr mark.1 (fun i j => (eq i j).symm),
      fun p => (no ((branch_product_congr (Q:=Q) eq eq e e).mp p)).elim,fun p => (off p).elim⟩
  refine ⟨D,mark.1,?_⟩
  intro b h
  obtain ⟨v,read⟩ := run b h
  have pin := (branch_target_cover w ee back face sq miss _ (views_product w.1 v v)).2 e
  have via := (branch_query w ee back face sq miss Q q e e).2.2 _ v
  refine ⟨v,via.trans (pin.symm.trans read),?_⟩
  intro c k
  exact ⟨fun eq => read.symm.trans ((branch_product_congr (Q:=Q) eq eq e e).trans (run c k).2),
    fun same => (branch_gate X b c Q D Q D).2.2 same (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)⟩

#print axioms branch_unit_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
