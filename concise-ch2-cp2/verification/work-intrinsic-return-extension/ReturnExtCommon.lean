import ReturnExtSpread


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- The product of the two legs is itself a common motion.
    The original incidence and commutation of parallel motions
    suffice without first choosing a phase or a root. -/
theorem ex_product (st : Start Q e f o) (g : sc_pair Q U V) :
    sc_pair Q (Chain V U) (Chain V U) := by
  have p := (start_iff.mp st).realizes.spine
  have v := sc_swap (fun _ _ => p.symmetric) g
  have w := sc_join v g
  refine ⟨w.1,w.1,?_⟩
  intro x y a b xa yb
  obtain ⟨k,yk,kb⟩ := yb
  obtain ⟨l,yl⟩ := g.1.1 y
  obtain ⟨t,lt⟩ := v.1.1 l
  have row := st.2.1 o p.origin V U (sc_parallel p v) (sc_parallel p g)
    (sc_fixed p v) (sc_fixed p g) y k l t b yk yl lt kb
  exact (w.2.2 xa ⟨l,yl,lt⟩).trans
    ⟨fun h => p.symmetric ((row a).mp (p.symmetric h)),
      fun h => p.symmetric ((row a).mpr (p.symmetric h))⟩

theorem ex_observe (st : Start Q e f o) (h : ex_once Q) (c : mi_common Q) :
    ro_law Q := by
  intro S s M N m x y xy sx
  obtain ⟨U,V,D,z,b,g,d,xz,bz,by'⟩ := h M N m x y xy
  obtain ⟨w,zw⟩ := g.1.1 z
  have sw := ro_shift s g xz zw sx
  have sb := c S s _ (ro_inverse (ex_product st g)) w b (show Chain V U b w from ⟨z,bz,zw⟩) sw
  exact c S s D d b y by' sb

#print axioms ex_product
#print axioms ex_observe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
