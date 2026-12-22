import OPCenterLandau

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Multiply the positive rows through the given endpoint. -/
def OPFact (Q : X → X → Prop) (e o m a : X) : Prop :=
  OPRowProduct Q e o (OPResidueBand Q e o m) m a

theorem op_fact_exists (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ a, OPFact Q e o m a := by
  obtain ⟨a,prod,_⟩ := op_band_product w hm
  exact ⟨a,prod⟩

theorem op_fact_zero (w : rw_marked Q e o f M D P)
    (prod : OPFact Q e o i u) (io : SameRow Q i o) : SameRow Q u e :=
  op_row_empty w prod io

theorem op_fact_step (w : rw_marked Q e o f M D P)
    (old : OPFact Q e o i u) (ij : IntrinsicSum Q i e j)
    (ju : am_mul Q e o j u v) : OPFact Q e o j v := by
  have hi := (op_row_counts w old).1
  have hj := rc_succ hi ij
  have hit : OPResidueBand Q e o j j :=
    ⟨hj,roc_live w hi ij,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  exact op_row_push hj hit (fun _ => op_band_remove w ij) old ij ju

/-- Only membership of each row and the row of the length matter. -/
theorem op_fact_relabel (w : rw_marked Q e o f M D P) {S T : X → Prop}
    (prod : OPRowProduct Q e o S i u) (ij : SameRow Q i j)
    (same : ∀ t, S t ↔ T t) : OPRowProduct Q e o T j u := by
  refine op_row_induct prod (fun U k x => ∀ l, SameRow Q k l →
    ∀ V : X → Prop, (∀ t, U t ↔ V t) → OPRowProduct Q e o V l x)
    ?_ ?_ j ij T same
  · intro U k x empty ko xe l kl V eq R start _
    exact start V l x (fun t vt => empty t ((eq t).mpr vt)) (am_trans (am_rev kl) ko) xe
  intro U V a k l x y hit ha drop rest _ kl ax m lm W eq
  refine op_row_push ha ((eq a).mp hit) ?_ rest ((ag_rows w am_refl am_refl lm).mp kl) ax
  intro t
  exact (drop t).trans ⟨fun h => ⟨(eq t).mp h.1,h.2⟩,fun h => ⟨(eq t).mpr h.1,h.2⟩⟩

/-- Remove the endpoint even when it was multiplied in another order. -/
theorem op_fact_strip (w : rw_marked Q e o f M D P) (hi : rc_count Q e o i)
    (ij : IntrinsicSum Q i e j) (prod : OPFact Q e o j v) :
    ∃ u, OPFact Q e o i u ∧ am_mul Q e o j u v := by
  have hj := rc_succ hi ij
  have hit : OPResidueBand Q e o j j :=
    ⟨hj,roc_live w hi ij,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨S,k,u,drop,rest,kj,ju⟩ := op_row_strip w prod hit hj
  refine ⟨u,op_fact_relabel w rest (rc_injective w kj ij am_refl) ?_,ju⟩
  exact fun t => (drop t).trans (op_band_remove w ij).symm

#print axioms OPFact
#print axioms op_fact_exists
#print axioms op_fact_zero
#print axioms op_fact_step
#print axioms op_fact_relabel
#print axioms op_fact_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
