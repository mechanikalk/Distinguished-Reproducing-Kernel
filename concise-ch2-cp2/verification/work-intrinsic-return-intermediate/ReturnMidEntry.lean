import ReturnMidOperators
import ReturnMidGap
import ReturnMidCycle
import ReturnMidSurjNames


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Record both the recovered cycle and the recovery rules at each
    finite depth. Reading a record still requires a proof. -/
theorem mi_fold (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    cl_datum K ↔ R (∃ x, mi_grow Q x) ∧ R (mi_returns Q) ∧
      R (∃ u, mi_quarter r.spine u) ∧
      R ((∃ u, mi_quarter r.spine u) ↔ ∃ d, ordered_products r.spine d) ∧
      R (cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow Q x) ∧ mi_returns Q) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R Q
  constructor
  · intro d
    have h := (mi_recovery.mp d).2
    have put := fold_write r n
    exact ⟨put _ h.1,put _ h.2,put _ (((mi_growth_split r).mp h.1).2),
      put _ (mi_quarter_full r),put _ mi_recovery,(fold_rules r n).1⟩
  intro h
  exact mi_recovery.mpr ⟨datum_full r.datum,fold_read n _ h.1,fold_read n _ h.2.1⟩

/-- A closed example with a genuinely moved scalar, full return
    on the loop-free branch, and two-sided inverses on point names. -/
theorem mi_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      Partners K L e f o ∧ cl_datum K ∧ (∃ x, mi_grow Q x) ∧ mi_two Q ∧
      (∃ I, ordered_phase r.spine I ∧ ¬ polar_code_eq (polar_code_star r.spine I) I ∧
        mi_quarter r.spine (I,polar_code_zero r.spine) ∧
        ordered_products r.spine (ordered_scale r.spine I)) ∧
      (∀ M, sc_pair Q M (Reverse M) →
        (∃ x, ProbeHit Q M x x) ∨ sc_datum (ProbeHit Q M)) ∧
      (∀ n, fold_record K n (∃ u, mi_quarter r.spine u)) ∧
      ∀ D, ro_sign_motion K L D → Bridge Q Q D ∧ ro_sign_motion K L (Reverse D) ∧
        RigidMap D ∧ (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
        (∀ x y, Chain (Reverse D) D x y ↔ x=y) := by
  obtain ⟨r,heat,asym⟩ := Concise.FieldModel.PolarLift.polar_model_total
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have law := ro_invariant r ((cl_iff r).mpr ((script_sign_history_iff r).mpr joint))
  let l := Concise.FieldModel.Euclid.complexListing
  let L := Concise.FieldModel.Listing.prod l l
  have du := nx_partner r
  have d := ro_exact.mpr ⟨datum_full r.datum,law⟩
  obtain ⟨g,t⟩ := (mi_joint r).mp law
  obtain ⟨I,ph,moved,q,prod,_⟩ := mi_operators r g
  exact ⟨_,_,_,_,_,_,r,du,d,g,t,⟨I,ph,moved,q,prod⟩,mi_cycle d,
    fun n => ((mi_fold r n).mp d).2.2.1,fun _ m => mi_surj_points du
      ((mi_surj_iff du).mp (mi_surj_list du L.encode L.back)) m⟩

#print axioms mi_fold
#print axioms mi_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
