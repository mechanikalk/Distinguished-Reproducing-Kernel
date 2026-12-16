import NativeOrbitReturnResults
import NativeOrbitReturnSample
import NativeOrbitReturnBound

/-! Read the geometric recovery, orbit projection and residual conditions at every accepted depth. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open Axis OrbitPlane

def OrbitReturnReport (Q : X → X → Prop) (e f i : X) :=
  RayReport Q e f i ∧
  (∀ (K : X → X → X → Prop) (a b c : X), OrbitSource K a b c → OrbitConclusions K a b c) ∧
  (∀ K : X → X → X → Prop, WholeComparison K ↔
    (∃ a b c, OrbitSource K a b c) ∧ Agree K (OrbitTable K)) ∧
  (∀ K : X → X → X → Prop, RealizesKernel Q e f i K →
    (Orient K e ↔ Sweep Q e) ∧ ∀ o, (Trial K e f o ↔ ReturnsAt K e f o) ∧
      (ReturnsAt K e f o ↔ Origin Q o ∧ MatchingSamples K)) ∧
  (∀ o, TotalSupport Q e f o ↔ DualTests Q e f o ∧ TwinRepresentative Q e f ∧
    Continuity.Cover Q e ∧ Continuity.Filled Q e ∧
    ∀ x, Radial Q e x → ¬ ¬ Continuity.Finite Q e f x) ∧
  (Sweep Q e ↔ NormStep Q e f) ∧
  ∀ o, Origin Q o → NormStep Q e f → RayRealization Q e f o ∧
    OrbitSource (Dual Q e true) e f o ∧ Agree (Dual Q e true) (OrbitTable (Dual Q e true))

theorem orbit_return_report (h : Three Q e f i) : OrbitReturnReport Q e f i := by
  refine ⟨ray_report h,fun _ _ _ _ => OrbitSource.conclusions,fun _ => whole_orbit_table,
    fun _ v => ⟨orientation_iff v,fun _ => ⟨trial_return v,samples_return_equiv v⟩⟩,
    fun _ => total_support_iff_no_huge,orbit_sweep_norm_step h,?_⟩
  intro o z step
  obtain ⟨_,real,_,r,_⟩ := same_origin_support h ((orbit_sweep_norm_step h).mpr step) z
  exact ⟨real,r.source,r.source.fixed_iff.mpr r⟩

def OrbitReturnLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => OrbitReturnReport Q e f i)

def WithOrbitReturn (Q : X → X → Prop) (e f i : X) :=
  Attach Q e f i (OrbitReturnLevels Q e f i)

theorem orbit_return_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (OrbitReturnLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => orbit_return_report h))).justified

theorem orbit_return_membership (x : X) : WithRays Q e f i x ↔ WithOrbitReturn Q e f i x :=
  ((ray_justified Q e f i).2.2.1 x).trans ((orbit_return_justified Q e f i).2.2.1 x).symm

theorem orbit_return_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRays Q e f i x) : OrbitReturnReport Q e f i :=
  (((orbit_return_membership x).mp out).2 n key).read.1

theorem orbit_return_realize {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRays Q e f i x) (z : Origin Q o) (step : NormStep Q e f) :
    RayRealization Q e f o ∧ OrbitSource (Dual Q e true) e f o ∧
    Agree (Dual Q e true) (OrbitTable (Dual Q e true)) :=
  (orbit_return_read key out).2.2.2.2.2.2 o z step

#print axioms OrbitReturnReport
#print axioms orbit_return_report
#print axioms OrbitReturnLevels
#print axioms WithOrbitReturn
#print axioms orbit_return_justified
#print axioms orbit_return_membership
#print axioms orbit_return_read
#print axioms orbit_return_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile
