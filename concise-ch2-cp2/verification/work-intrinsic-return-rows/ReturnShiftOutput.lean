import ReturnShiftForce
import ReturnShiftBoth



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


/-- The two one-sided witness tests determine the full row of every
    reciprocal label, including the row with no hits. -/
theorem sh_profile (r : ReturnsAt K e f o)
    (h : Dual (Links K) e false x y t) (w : X) :
    Links K t w ↔ sh_probe K x y w := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,only⟩ := dual_value p anc ab false x y
  refine ⟨sh_probe_of r h,?_⟩
  rintro ⟨⟨a,d,ha,ad,dw⟩,b,u,_,bu,uw⟩
  rcases ca_origin r x with eq|nx
  · subst x
    have ue := datum_functional r.datum _ _ _ _ bu (r.1.1 b)
    have et := (only e (sh_empty r y)).trans (only t h).symm
    exact (ue.trans et) ▸ uw
  have hit := (sh_pre r x y d).mp (.inr ⟨a,(sh_force r nx).mp ha,ad⟩)
  exact ((only d hit).trans (only t h).symm) ▸ dw

/-- The label test uses actual old outputs, so row equivalence implies
    equality here even when equality of arbitrary point names is unavailable. -/
theorem sh_same (r : ReturnsAt K e f o) (c : K a b u) (d : K x y v)
    (g : SameRow (Links K) u v) : u=v := by
  obtain ⟨_,ba⟩ := Escape.table_value r b a
  obtain ⟨_,yx⟩ := Escape.table_value r y x
  rcases axis_split r.spine (Cycle.flip r c ba).radial (Cycle.flip r d yx).radial with eq|ne
  · exact eq
  exact (r.thin g ne).elim

/-- The compact table itself supplies every candidate output. The
    simultaneous row test chooses its hyperbolic partner uniquely. -/
theorem sh_exact (r : ReturnsAt K e f o) :
    Agree (sh_table K) (Dual (Links K) e false) := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have emitted {x y t} (h : Dual (Links K) e false x y t) :=
    nx_positive (nx_partner r) h
  intro x y z
  constructor
  · rintro ⟨⟨a,b,c⟩,test⟩
    obtain ⟨t,_,cell,_⟩ := dual_value p anc ab false x y
    obtain ⟨d,g⟩ := emitted cell
    have row : SameRow (Links K) z t :=
      fun w => (test w).trans (sh_profile r cell w).symm
    exact (sh_same r c g row).symm ▸ cell
  intro cell
  obtain ⟨d,g⟩ := emitted cell
  exact ⟨⟨d,e,g⟩,sh_profile r cell⟩

#print axioms sh_profile
#print axioms sh_same
#print axioms sh_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
