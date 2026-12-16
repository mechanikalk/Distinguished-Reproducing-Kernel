import ReturnLanguageLaw
import ReturnLanguageDual
import ReturnLanguageMeasure
import ReturnLanguageLogicMeaning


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

/-- A point-only test on any supplied ternary table. Unlike ptl_cells
    it also tests admissibility of the underlying comparisons. -/
def ptl_table (K : X → X → X → Prop) :=
  ∃ e o, fc_basis (Links K) e o ∧ Agree K (ptl_compact (Links K) e)

theorem ptl_table_iff : ptl_table K ↔ ir_table K := by
  constructor
  · rintro ⟨e,o,h,m⟩
    obtain ⟨g,c⟩ := fc_iff.mp h
    exact ⟨e,o,g,c,fun x y z => (m x y z).trans (ptl_cp h x y z)⟩
  rintro ⟨e,o,g,c,m⟩
  have h := fc_iff.mpr ⟨g,c⟩
  exact ⟨e,o,h,fun x y z => (m x y z).trans (ptl_cp h x y z).symm⟩

theorem ptl_unit (h : fc_basis Q e o) (k : fc_basis Q a b) :
    Agree (ptl_compact Q e) (ptl_compact Q a) ↔ a=e := by
  obtain ⟨g,c⟩ := fc_iff.mp h
  obtain ⟨u,v⟩ := fc_iff.mp k
  constructor
  · intro eq
    exact ir_unit g c u v (fun x y z =>
      (ptl_cp h x y z).symm.trans ((eq x y z).trans (ptl_cp k x y z)))
  rintro rfl
  exact fun _ _ _ => Iff.rfl

theorem ptl_fix (h : fc_basis Q e o) :
    let K := Dual Q e true
    ptl_table K ∧ Equivalent Q (Links K) ∧ ptl_sentence (Links K) ∧
      Agree (Seed.Rebuild K) K ∧
      Agree (ptl_compact (Links K) e) (ptl_compact Q e) ∧
      Agree (ptl_hyperbolic (Links K) e) (ptl_hyperbolic Q e) ∧
      Agree (ReadQ K) (ptl_cpq Q e) ∧ Agree (ReadS K) (ptl_cps Q e) := by
  obtain ⟨g,c⟩ := fc_iff.mp h
  obtain ⟨l,r,t,s,q,m,_⟩ := fc_feedback h
  obtain ⟨u,v,_⟩ := ptl_measure h
  exact ⟨ptl_table_iff.mpr (ir_reproduce g c),l,ptl_datum.mpr ⟨e,o,fc_iff.mp r⟩,t,
    fun x y z => (ptl_cp r x y z).trans ((s true x y z).symm.trans (ptl_cp h x y z).symm),
    fun x y z => (ptl_ch r x y z).trans ((s false x y z).symm.trans (ptl_ch h x y z).symm),
    fun x y z => (q x y z).trans (u x y z).symm,
    fun x y z => (m x y z).trans (v x y z).symm⟩

#print axioms ptl_table
#print axioms ptl_table_iff
#print axioms ptl_unit
#print axioms ptl_fix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
