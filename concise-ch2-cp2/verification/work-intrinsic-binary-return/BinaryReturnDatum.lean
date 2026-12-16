import BinaryReturnDegree
import BinaryReturnNat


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

/-- All marked points are bound here. The sole free relation is Q. -/
def br_datum (Q : X → X → Prop) :=
  ∃ e f o, br_law Q e f o ∧ rl_round Q e o

theorem br_iff :
    br_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A := by
  constructor
  · rintro ⟨e,f,o,h,rep⟩
    exact ⟨_,h.1,br_solution h rep⟩
  rintro ⟨A,s,d⟩
  obtain ⟨e,i,o,h⟩ := cl_unmarked.mp d
  obtain ⟨f,k,t⟩ := br_fixed.mpr ⟨A,i,s,h⟩
  exact ⟨e,f,o,k,t⟩

theorem br_contact :
    br_datum Q ↔ (∃ e i o, Start Q e i o) ∧ contact_repeat Q := by
  constructor
  · rintro ⟨e,f,o,h,rep⟩
    have one := br_once_of h rep
    obtain ⟨i,st⟩ := br_plain.mp ⟨f,h,one⟩
    exact ⟨⟨e,i,o,st⟩,(br_repeat_iff h one).mp rep⟩
  rintro ⟨⟨e,i,o,st⟩,c⟩
  obtain ⟨f,h,one⟩ := br_plain.mpr ⟨i,st⟩
  exact ⟨e,f,o,h,(br_repeat_iff h one).mpr c⟩

/-- Repetition is a property of the incidence graph across *all*
    returned tables. One cannot fix a failed test by moving the marks. -/
theorem br_all (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ cl_datum K := by
  constructor
  · intro d
    exact cl_exact.mpr ⟨datum_full r.datum,(cl_iff r).mpr
      ((contact_incidence r s).mp (br_contact.mp d).2)⟩
  exact fun d => br_iff.mpr ⟨K,s,d⟩

/-- Non-projective normalization. The output of the origin and
    every scale factor preserving the actual answers coincide. -/
theorem br_scale (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i, ReturnsAt A e i o ∧
      (∀ a b c, ReturnsAt A a b c → c=o ∧ a=e) ∧
      (∀ c, (∀ x y z, A x y z → ∃ w, Times (Links A) e i c z w ∧ A x y w) ↔ c=e) ∧
      ∀ K : X → X → X → Prop, Equivalent Q (Links K) →
        ∀ a b c, ReturnsAt K a b c → c=o ∧ (Agree K A ↔ K o o e) := by
  intro A
  obtain ⟨i,_,r⟩ := br_single h one
  obtain ⟨_,t⟩ := br_realizes h one
  refine ⟨i,r,fun _ _ _ v => r.source.chart_marks v.source,r.scale_only,?_⟩
  intro K s a b c u
  have k : RealizesTable Q a b c K :=
    ⟨u.datum,fun x y => (s x y).trans (u.expand.edges x y)⟩
  have co := t.spine.pin k.spine.origin
  refine ⟨co,fun v => (v o o e).mpr (r.1.1 o),?_⟩
  intro l
  subst c
  exact (k.unit t).mpr (datum_functional u.datum _ _ _ _ (u.1.1 o) l)

#print axioms br_datum
#print axioms br_iff
#print axioms br_contact
#print axioms br_all
#print axioms br_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
