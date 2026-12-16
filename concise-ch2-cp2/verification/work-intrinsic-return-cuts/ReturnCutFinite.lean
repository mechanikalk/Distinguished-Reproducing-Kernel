import ReturnCutDirected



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


variable {S T : X → Prop}

/-- A single intermediate is as good as every admissible observation
    in a finite history. No hypothesis of growth or attainment. -/
theorem kc_finite (r : ReturnsAt K e f o) (nx : x≠o) (fs : Batch S) :
    ∃ y d, fr_path K e f o x y d ∧
      ∀ z j, S z → fr_path K e f o x z j → NormBelow (Links K) e f d j := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨U,finite,read⟩ := fs
  have all := finite (fun A => ∃ y d, fr_path K e f o x y d ∧
      ∀ z j, A z → fr_path K e f o x z j → NormBelow (Links K) e f d j) (by
        obtain ⟨d,g⟩ := fr_start r x
        exact ⟨_,_,g,fun _ _ h => h.elim⟩) (by
        rintro A a ⟨y,i,g,prev⟩
        rcases kc_decide r x a with ⟨j,h⟩|no
        · obtain ⟨w,k,trial,ki,kj⟩ := kc_directed r nx g h
          refine ⟨w,k,trial,?_⟩
          rintro z l (az|rfl) path
          · exact norm_trans p anc ki (prev z l az path)
          exact fr_single r h path ▸ kj
        refine ⟨y,i,g,?_⟩
        rintro z l (az|rfl) path
        · exact prev z l az path
        exact (no l path).elim)
  obtain ⟨y,d,g,best⟩ := all
  exact ⟨y,d,g,fun z j sz => best z j ((read z).mp sz)⟩

/-- Compare against an arbitrary finite history and avoid an independent
    finite list, including any previously generated output labels. -/
def kc_fresh (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, x≠o → ∀ S T : X → Prop, Batch S → Batch T →
    ∃ y d, fr_path K e f o x y d ∧
      (∀ z j, S z → fr_path K e f o x z j → NormBelow (Links K) e f d j) ∧
      ∀ u, T u → ¬ SameRow (Links K) y u

theorem kc_fresh_iff (r : ReturnsAt K e f o) :
    kc_fresh K e f o ↔ fr_progress K e f o := by
  constructor
  · intro grow x nx y d g T ft
    obtain ⟨z,j,h,all,new⟩ := grow x nx _ T (Release.single y) ft
    exact ⟨z,j,h,all y d rfl g,new⟩
  intro grow x nx S T fs ft
  obtain ⟨y,d,g,all⟩ := kc_finite r nx fs
  obtain ⟨z,j,h,le,new⟩ := grow x nx y d g T ft
  exact ⟨z,j,h,fun w k sw v => norm_trans r.spine (geometry r).2.1 le (all w k sw v),new⟩

#print axioms kc_finite
#print axioms kc_fresh
#print axioms kc_fresh_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
