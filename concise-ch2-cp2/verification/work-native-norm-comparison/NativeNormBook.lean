import NativeNormRecover

/-! Attach the measured scalar arithmetic and comparison results without changing accepted membership. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

open Axis

def RatioReport (Q : X → X → Prop) (e f i : X) :=
  UnitReport Q e f i ∧
  (∀ K : X → X → X → Prop, WholeComparison K → RatioOutput K) ∧
  (∀ K L : X → X → X → Prop, WholeComparison K → FullReply K L → RatioOutput L) ∧
  (Direction.Sweep Q e → ∃ o, RatioRealization Q e f o)

theorem ratio_report (h : Three Q e f i) : RatioReport Q e f i := by
  refine ⟨unit_report h,fun _ => WholeComparison.ratios,fun _ _ => WholeComparison.reply_ratios,?_⟩
  intro sweep
  obtain ⟨⟨o,sup⟩,_⟩ := total_levels.mp ⟨supported_total.mp h,sweep⟩
  exact ⟨o,norm_supported sup⟩

def RatioLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => RatioReport Q e f i)

def WithRatios (Q : X → X → Prop) (e f i : X) := Attach Q e f i (RatioLevels Q e f i)

theorem ratio_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (RatioLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => ratio_report h))).justified

theorem ratio_membership (x : X) : WithUnitRegions Q e f i x ↔ WithRatios Q e f i x :=
  (unit_membership x).symm.trans ((paired_membership x).symm.trans ((totalBook_iff x).trans
    (((ratio_justified Q e f i).2.2.1 x).trans (checked_iff x).symm).symm))

theorem ratio_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithUnitRegions Q e f i x) : RatioReport Q e f i :=
  (((ratio_membership x).mp out).2 n key).read.1

theorem ratio_recovered {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithUnitRegions Q e f i x) (sweep : Direction.Sweep Q e) :
    ∃ o, RatioRealization Q e f o :=
  (ratio_read key out).2.2.2 sweep

#print axioms RatioReport
#print axioms ratio_report
#print axioms RatioLevels
#print axioms WithRatios
#print axioms ratio_justified
#print axioms ratio_membership
#print axioms ratio_read
#print axioms ratio_recovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile
