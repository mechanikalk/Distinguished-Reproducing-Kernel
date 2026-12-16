import SignedBefore
import SignedBeforeBound
import SignedUnitReturn
import SignedUnitGrowth
import SignedAltExamples
import SignedOrbitTables

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Fold back the kernel comparison on every paired evaluation,
    including the proposed change of the constant row. -/
theorem hs_before_actions (valid : hs_face K) :
    ∀ H J, pmv_pair (Links K) H J → dr_pair K H J := by
  intro H J p
  obtain ⟨i,s|s⟩ := hs_face_runs.mp valid
  · exact (hs_orbit_tables s p).1
  exact (hs_orbit_tables s p).2

theorem hs_before_check (valid : hs_face K) (unit : ConstantRow K o e) :
    (¬ ∀ z, Aligned (Links K) e z) ∧
    ∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z := by
  have same : ∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z :=
    fun H p _ _ xu y z => ((hs_before_actions valid H Eq p).2.2 xu (Eq.refl y) z).1
  exact ⟨hs_before_nonflat unit (hs_before_origin valid unit) same,same⟩

/-- A damaged table can have the original unit and contacts, and
    even rebuild correctly, without itself being a possible output. -/
theorem hs_prior_repaired :
    ∃ (X : Type) (K U : X → X → X → Prop), hs_face K ∧
      (∃ x y z, U x y z) ∧ Equivalent (Links K) (Links U) ∧
      (∀ i, hs_unit K i ↔ hs_unit U i) ∧
      (¬ ∀ x y z, K x y z ↔ U x y z) ∧
      (∀ x y z, hs_rebuild U x y z ↔ K x y z) ∧
      ¬ ∃ V : X → X → X → Prop, ∀ x y z, hs_rebuild V x y z ↔ U x y z := by
  obtain ⟨X,_,K,_,U,valid,_,gap,_,_,_,_,fix,_⟩ := hs_return_counterexample
  obtain ⟨i,a,row⟩ := hs_face_unit valid
  have hit : ∃ x y z, U x y z := ⟨a,a,i,((gap.1.1 a i).mp row) a⟩
  have fail : ¬ ∃ V : X → X → X → Prop, ∀ x y z, hs_rebuild V x y z ↔ U x y z :=
    fun prev => gap.2.2.2.2.1 (hs_prior_range.mpr ⟨hit,prev⟩)
  exact ⟨X,K,U,valid,hit,gap.1.2.2.1,fun j =>
    ⟨fun ⟨b,h⟩ => ⟨b,(gap.1.1 b j).mp h⟩,fun ⟨b,h⟩ => ⟨b,(gap.1.1 b j).mpr h⟩⟩,
    fun same => fail ⟨U,fun x y z => (fix x y z).trans (same x y z)⟩,fix,fail⟩

/-- The contact relation is read on the face with a positive
    unit contact. Read the compact column from its recovered mate.
    A finite record containing the unit cannot hold all its answers. -/
theorem hs_before_record (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (one : Q e e) (keep : hs_unit_trial Q e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e) :
    ∃ K L a b, pure_record K (pure_record L
      (hs_geometry Q e a b K L ∧ Equivalent Q (Links L) ∧
       hs_unit K e ∧ hs_unit L e ∧ hs_unit_trial Q e ∧
       (∀ H J, pmv_pair Q H J → dr_pair K H J ∧ dr_pair L H J) ∧
       (∃ z, rd_cut Q (fun _ => True) (Q e) ∧
         rd_cut Q (Q e) (fun x => Q e x ∧ Q z x) ∧
         rd_cut Q (fun x => Q e x ∧ Q z x) (fun _ => False)) ∧
       (∀ A B C D E, rd_cut Q A B → rd_cut Q B C → rd_cut Q C D → rd_cut Q D E → False) ∧
       ∀ S T : X → Prop, Release.Batch S → S e →
         (∀ x, S x → ∃ y, K x e y ∧ T y) →
         ∃ x y, S x ∧ K x e y ∧ T y ∧ ∀ z, S z → ¬ SameRow Q z y)) := by
  obtain ⟨K,L,sol,side,k,l,_⟩ := hs_unit_select sym zero one keep turn joint g oe
  obtain ⟨a,b,geo⟩ := hs_report sol
  obtain ⟨lower,upper⟩ := hs_unit_depth sym zero one keep turn joint g oe
  have tests := (hs_unit_joint.mpr ⟨K,L,sol,side⟩).2.2.1
  exact ⟨K,L,a,b,(au_both (rax_solution_iff.mp sol)).mpr
    ⟨geo,side,k,l,tests,fun _ _ => hs_orbit_tables sol,lower,upper,
      fun _ _ => hs_unit_growth sol⟩⟩

#print axioms hs_before_actions
#print axioms hs_before_check
#print axioms hs_prior_repaired
#print axioms hs_before_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
