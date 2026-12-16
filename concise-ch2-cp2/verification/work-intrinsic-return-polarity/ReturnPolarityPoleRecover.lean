import ReturnPolarityPole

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



variable {L : X → X → X → Prop}

/-- The reciprocal kernel alone recovers the incoming incidence.
    Use its own intrinsic sum and its own origin in the edge test. -/
theorem po_pole_edges (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent Q (NegativeEdges L) ∧ Equivalent Q (TableEdges L) := by
  obtain ⟨ed,_,_,_,pole,_⟩ := po_pole_reply g r
  have p := po_opposite g.1
  have sym := po_sym g.1 p
  have orig (a : X) : Origin (KernelEdges L) a ↔ a=o :=
    (ed.origin a).symm.trans ((po_org g.1 p).trans
      ((ex_projections (gr_exact.mp g)).2.1 a).1)
  have neg : Equivalent Q (NegativeEdges L) := by
    intro x y
    constructor
    · intro xy
      obtain ⟨u,xu,h⟩ := (po_twice g.1 y x).mpr (g.1.1 _ _ xy)
      exact ⟨o,u,(orig o).mpr rfl,(ed.sum x u o).mp xu,(ed u y).mp (sym _ _ h)⟩
    rintro ⟨a,u,za,xu,h⟩
    have ao := (orig a).mp za
    subst a
    exact g.1.1 _ _ ((po_twice g.1 y x).mp
      ⟨u,(ed.sum x u o).mpr xu,sym _ _ ((ed u y).mpr h)⟩)
  refine ⟨neg,fun x y => ⟨fun h => .inl ⟨pole,(neg x y).mp h⟩,?_⟩⟩
  rintro (⟨_,h⟩|⟨np,_⟩)
  · exact (neg x y).mpr h
  exact False.elim (np pole)

/-- The second table determines both tables. The unit and incidence
    in these formulas are extracted from the second table itself. -/
theorem po_pole_recover (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Agree L (Seed.Rebuild L) ∧
    Agree K (fun x y z => ∃ a b, ConstantRow L a b ∧ Dual (TableEdges L) b true x y z) := by
  obtain ⟨k,l⟩ := (uf_test g).mp r
  obtain ⟨_,_,_,row,pole,_⟩ := po_pole_reply g r
  have eq := (po_pole_edges g r).2
  constructor
  · intro x y z
    have a := (l x y z).trans (eq.dual e false x y z)
    refine ⟨fun h => ⟨o,e,(row o e).mpr ⟨rfl,rfl⟩,.inl ⟨pole,a.mp h⟩⟩,?_⟩
    rintro ⟨u,v,c,(⟨_,h⟩|⟨np,_⟩)⟩
    · exact a.mpr (((row u v).mp c).2 ▸ h)
    exact False.elim (np pole)
  intro x y z
  have a := (k x y z).trans (eq.dual e true x y z)
  refine ⟨fun h => ⟨o,e,(row o e).mpr ⟨rfl,rfl⟩,a.mp h⟩,?_⟩
  rintro ⟨u,v,c,h⟩
  exact a.mpr (((row u v).mp c).2 ▸ h)

#print axioms po_pole_edges
#print axioms po_pole_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
