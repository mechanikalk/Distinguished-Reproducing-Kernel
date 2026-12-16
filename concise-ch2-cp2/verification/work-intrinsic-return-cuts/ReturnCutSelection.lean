import ReturnCutBlind
import ReturnCutProduct
import ReturnCutPole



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- The compact side must pass the existing survey and orbit return.
    The other side must meet the product test against it. Neither a
    power, a denominator convention nor a family index is specified. -/
def kc_trial (K L : X → X → X → Prop) (e f o : X) :=
  SurveyInput (KernelEdges K) K e f o ∧ OrbitReturn (KernelEdges K) K e f o ∧
    kc_product K L e o

theorem kc_trial_iff : kc_trial K L e f o ↔ Partners K L e f o := by
  constructor
  · rintro ⟨survey,walk,prod⟩
    have r := datum_returns_at (survey.near.datum walk)
    exact (kc_product_iff r).mp prod
  intro du
  obtain ⟨survey,walk⟩ := exact_recovery.mpr (complete_test_iff.mpr du.1)
  exact ⟨survey,walk,(kc_product_iff (datum_returns_at du.1)).mpr du⟩

/-- Selection at fixed incidence and unit. The second coordinate mark
    and the origin of the competing trial are not fixed in the test. -/
theorem kc_select (st : Start Q e f o) :
    kc_trial (Dual Q e true) (Dual Q e false) e f o ∧
    ∀ K L i j, Equivalent Q (KernelEdges K) → kc_trial K L e i j →
      j=o ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  have a := sx_table st
  obtain ⟨p,anc,ab,k⟩ := datum_iff.mp a.1
  have du : Partners (Dual Q e true) (Dual Q e false) e f o :=
    partners_iff.mpr ⟨p,anc,ab,k,a.2.dual e false⟩
  refine ⟨kc_trial_iff.mpr du,?_⟩
  intro U V i j w test
  have dv := kc_trial_iff.mp test
  have g : Equivalent (KernelEdges U) (KernelEdges (Dual Q e true)) :=
    fun x y => (w x y).symm.trans (a.2 x y)
  exact ⟨p.pin ((g.origin j).mp dv.1.spine.origin),dv.unique du g⟩

/-- Every successful trial supplies its own incidence geometry. At the
    same unit, either member determines the entire ordered pair. -/
theorem kc_classify :
    kc_trial K L e f o ↔
      Start (KernelEdges K) e f o ∧ Agree K (Dual (KernelEdges K) e true) ∧
        Agree L (Dual (KernelEdges K) e false) := by
  constructor
  · intro g
    have du := kc_trial_iff.mp g
    exact ⟨(start_realizes.mp (datum_table du.1)).1,(partners_iff.mp du).2.2.2⟩
  rintro ⟨st,k,l⟩
  have t := sx_table st
  have h := t.spine
  have s := (commute_presents h).mp t.presents
  exact kc_trial_iff.mpr (partners_iff.mpr ⟨h,s.1,(commute_abelian h).mp s.2,k,l⟩)

/-- No shared exponent is postulated. Each independent candidate is
    tested at its own nonsingular entry. -/
theorem kc_degrees (g : kc_trial K L e f o) :
    let Q := Links K
    ∃ t a d z, Plus Q e f e e t ∧ Plus Q e f e a o ∧
      K e e d ∧ L a e z ∧ Times Q e f d z e ∧
      ∀ m n : Nat, (Power Q e f t m d ∧
        ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3) := by
  have du := kc_trial_iff.mp g
  have r := datum_returns_at du.1
  obtain ⟨t,_,d,two,_,_,_,cell,_⟩ := Temperature.first r
  obtain ⟨a,z,minus,sz,inv,iffn⟩ := kc_pole du two cell
  exact ⟨t,a,d,z,two,minus,cell,sz,inv,fun m n => and_congr (bn_unit_degree r two cell m) (iffn n)⟩

#print axioms kc_trial
#print axioms kc_trial_iff
#print axioms kc_select
#print axioms kc_classify
#print axioms kc_degrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
