import NativeRayResults

/-! Read back the geometric arithmetic at every accepted depth, retaining the previous membership criterion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

open Axis

def RayRealization (Q : X → X → Prop) (e f o : X) :=
  RatioRealization Q e f o ∧ RayGeometry Q e o ∧ RayArithmetic Q e (Returned Q e f o) ∧
    ∃ K, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ RayOutput K

def RayReport (Q : X → X → Prop) (e f i : X) :=
  RatioReport Q e f i ∧
  (∀ K : X → X → X → Prop, WholeComparison K → RayOutput K) ∧
  (∀ K L : X → X → X → Prop, WholeComparison K → FullReply K L → RayOutput L) ∧
  (Direction.Sweep Q e → ∃ o, RayRealization Q e f o)

theorem ray_report (h : Three Q e f i) : RayReport Q e f i := by
  have earlier := ratio_report h
  refine ⟨earlier,fun _ => WholeComparison.rays,fun _ _ => WholeComparison.reply_rays,?_⟩
  intro sweep
  obtain ⟨o,sup⟩ := earlier.2.2.2 sweep
  obtain ⟨K,r,a,_⟩ := sup.2.2
  obtain ⟨output,geom,arith⟩ := ray_return r a
  exact ⟨o,sup,geom,arith,K,r,a,output⟩

def RayLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => RayReport Q e f i)

def WithRays (Q : X → X → Prop) (e f i : X) := Attach Q e f i (RayLevels Q e f i)

theorem ray_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (RayLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => ray_report h))).justified

theorem ray_membership (x : X) : WithRatios Q e f i x ↔ WithRays Q e f i x :=
  ((ratio_justified Q e f i).2.2.1 x).trans ((ray_justified Q e f i).2.2.1 x).symm

theorem ray_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRatios Q e f i x) : RayReport Q e f i :=
  (((ray_membership x).mp out).2 n key).read.1

theorem ray_recovered {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRatios Q e f i x) (sweep : Direction.Sweep Q e) :
    ∃ o, RayRealization Q e f o :=
  (ray_read key out).2.2.2 sweep

#print axioms RayRealization
#print axioms RayReport
#print axioms ray_report
#print axioms RayLevels
#print axioms WithRays
#print axioms ray_justified
#print axioms ray_membership
#print axioms ray_read
#print axioms ray_recovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile
