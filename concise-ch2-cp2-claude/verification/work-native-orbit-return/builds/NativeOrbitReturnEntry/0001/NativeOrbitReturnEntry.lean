import NativeOrbitReturnBook
import NativeOrbitReturnDirect

/-! Fold the direct chart construction into the existing point membership statement. Both the original graph and the table of its derived entries are covered. -/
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

def DirectReport (Q : X → X → Prop) (e f i : X) :=
  OrbitReturnReport Q e f i ∧
  ∀ (K : X → X → X → Prop) (a b c : X), OrbitSource K a b c →
    DirectMeasurements (Links K) a b c ∧ DirectOperations (Links K) a b ∧
    ∀ L, Equivalent (Links K) (Links L) → OrbitSource L a b c →
      Agree (OrbitTable K) (OrbitTable L)

theorem to_direct_report (r : OrbitReturnReport Q e f i) : DirectReport Q e f i := by
  refine ⟨r,fun K a b c s => ⟨s.measurements,s.operations,?_⟩⟩
  intro L eq h
  have p := r.2.1 K a b c s
  have q := r.2.1 L a b c h
  exact orbit_same_graph p.2.1 q.2.1 (fun x y =>
    (p.2.2.1 x y).symm.trans ((eq x y).trans (q.2.2.1 x y)))

def DirectLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => DirectReport Q e f i)

def WithDirect (Q : X → X → Prop) (e f i : X) := Attach Q e f i (DirectLevels Q e f i)

theorem direct_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (DirectLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr
    (fun h _ => to_direct_report (orbit_return_report h)))).justified

theorem direct_membership (x : X) : WithRays Q e f i x ↔ WithDirect Q e f i x :=
  (orbit_return_membership x).trans (((orbit_return_justified Q e f i).2.2.1 x).trans
    ((direct_justified Q e f i).2.2.1 x).symm)

theorem direct_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRays Q e f i x) : DirectReport Q e f i :=
  (((direct_membership x).mp out).2 n key).read.1

#print axioms DirectReport
#print axioms to_direct_report
#print axioms DirectLevels
#print axioms WithDirect
#print axioms direct_justified
#print axioms direct_membership
#print axioms direct_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
