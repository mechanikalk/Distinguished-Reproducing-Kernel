import NativeOrbitReturnProjection
import NativeOrbitReturnScale
import NativeOrbitReturnFlat

/-! Read the conclusions in the regenerated table and all its replies. Stability under entrywise equivalence is explicit for the general proposition schema. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

def OrbitConclusions (K : X → X → X → Prop) (e f o : X) :=
  let T := OrbitTable K
  RecoveredGeometry K e f o ∧
  ReturnsAt T e f o ∧ Equivalent (Links K) (Links T) ∧
  Agree (OrbitTable T) T ∧ Agree T (Necessary (Links K) e f o) ∧
  (Agree K T ↔ ReturnsAt K e f o) ∧
  (∀ L i k, OrbitSource L e i k → Equivalent (Links K) (Links L) →
    Agree L (OrbitTable L) → Agree L T) ∧
  RecoveredGeometry T e f o ∧ WholeComparison T ∧ RayOutput T ∧
  (∀ D, Coupled T D ↔ Transport T D) ∧
  (∀ P : (X → X → X → Prop) → Prop, (∀ A B, Agree A B → P A → P B) →
    (P T ↔ ∀ L, FullReply T L → P L)) ∧
  ∀ L, FullReply T L → WholeComparison L ∧ Agree L (OrbitTable L) ∧ RayOutput L

theorem OrbitSource.conclusions (s : OrbitSource K e f o) : OrbitConclusions K e f o := by
  obtain ⟨r,h⟩ := s.output
  have w := datum_full r.datum
  refine ⟨s.geometry,r,h,s.repeat,s.necessary,s.fixed_iff,fun _ _ _ => s.unique,
    r.source.geometry,w,w.rays,r.coupled_iff,w.propositions,?_⟩
  intro L reply
  have a := (w.fold reply).1
  exact ⟨a,(whole_orbit_table.mp a).2,a.rays⟩

theorem whole_orbit_conclusions (w : WholeComparison K) :
    Agree K (OrbitTable K) ∧ ∃ e f o, OrbitCriteria K e f o ∧ OrbitConclusions K e f o := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨r.source.fixed_iff.mpr r,_,_,_,orbit_criteria_iff.mpr r,r.source.conclusions⟩

theorem orbit_nonempty_iff :
    (∃ K : X → X → X → Prop, WholeComparison K) ↔
    ∃ (K : X → X → X → Prop) (e f o : X), OrbitSource K e f o := by
  constructor
  · rintro ⟨K,w⟩
    exact ⟨K,(whole_orbit_table.mp w).1⟩
  rintro ⟨_,_,_,_,s⟩
  exact ⟨_,datum_full s.output.1.datum⟩

#print axioms OrbitConclusions
#print axioms OrbitSource.conclusions
#print axioms whole_orbit_conclusions
#print axioms orbit_nonempty_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
