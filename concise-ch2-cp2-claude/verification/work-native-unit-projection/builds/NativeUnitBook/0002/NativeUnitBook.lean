import NativeUnitDecode

/-! Read the region tests, order and hyperbolic inequality at every accepted level. With sweep they apply to the incidence of the supported solution. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b c r z w k n : X}

open Axis

def UnitRealization (Q : X → X → Prop) (e f : X) :=
  ∃ K o, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ UnitLaws Q e f o ∧ UnitOutput K ∧
    ∃ L, ValueGraph (PositiveValues K) L ∧ GraphRegions L ∧ TableDrawings L ∧
      Agree (Reconstruction L) K

theorem unit_realization (sup : SupportedTotal Q e f i) (sweep : Direction.Sweep Q e) :
    UnitRealization Q e f := by
  obtain ⟨K,o,m,u,_⟩ := paired_witness sup sweep
  exact ⟨K,o,m,u,unit_laws (move_tests (links_tests m.datum) u.reverse),
    (datum_full m.datum).regions,unit_output_witness m⟩

def UnitReport (Q : X → X → Prop) (e f i : X) :=
  PairedReport Q e f i ∧
  (∀ K : X → X → X → Prop, WholeComparison K → UnitOutput K) ∧
  (∀ K L : X → X → X → Prop, WholeComparison K → FullReply K L → UnitOutput L) ∧
  (∀ (K : X → X → X → Prop) (D : X → X → Prop) x y,
    OrbitPlane.Transport K D → D x y → SameRegion (Links K) (Links K) x y) ∧
  (Direction.Sweep Q e → UnitRealization Q e f)

theorem unit_report (h : Three Q e f i) : UnitReport Q e f i :=
  ⟨paired_report h,fun _ => WholeComparison.regions,fun _ _ => WholeComparison.reply_regions,
    fun _ _ _ _ => regions_transport,unit_realization (supported_total.mp h)⟩

def UnitLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => UnitReport Q e f i)

def WithUnitRegions (Q : X → X → Prop) (e f i : X) := Attach Q e f i (UnitLevels Q e f i)

theorem unit_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (UnitLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => unit_report h))).justified

theorem unit_membership (x : X) : WithPaired Q e f i x ↔ WithUnitRegions Q e f i x :=
  (paired_membership x).symm.trans ((totalBook_iff x).trans
    (((unit_justified Q e f i).2.2.1 x).trans (checked_iff x).symm).symm)

theorem unit_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithPaired Q e f i x) : UnitReport Q e f i :=
  (((unit_membership x).mp out).2 n key).read.1

theorem unit_recovered {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithPaired Q e f i x) (sweep : Direction.Sweep Q e) : UnitRealization Q e f :=
  (unit_read key out).2.2.2.2 sweep

#print axioms UnitRealization
#print axioms unit_realization
#print axioms UnitReport
#print axioms unit_report
#print axioms UnitLevels
#print axioms WithUnitRegions
#print axioms unit_justified
#print axioms unit_membership
#print axioms unit_read
#print axioms unit_recovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile
