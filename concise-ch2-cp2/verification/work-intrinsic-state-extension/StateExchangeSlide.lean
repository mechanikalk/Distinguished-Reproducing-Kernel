import StateExchangeBase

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


local notation "L" => Links K


theorem se_pin (h : se_setup K e i o D) (hz : Origin L z) : z=o := by
  obtain ⟨_,ne,ax,_⟩ := id h
  exact (ax z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right (fun p => p.live ne hz)

theorem se_live (h : se_setup K e i o D) : ¬ Origin L i := by
  obtain ⟨_,ne,_,_,c,ei,_⟩ := id h
  exact fun z => ne ((c.bridge.origin ei).mpr z)

theorem se_begin (h : se_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z := by
  have ni := se_live h
  have pin : ∀ {z}, Origin L z → z=o := fun {_} => se_pin h
  obtain ⟨ho,_,ax,_,_,_,_,_,_,_,A,s,oe⟩ := id h
  rcases ax z a with rfl|⟨M,N,m,ez⟩
  · refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  exact ⟨_,via_motion (linked_reverse m).parallel ni s,o,e,m.fixes ho pin,oe,ez⟩

theorem se_slide (h : se_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y := by
  have ni := se_live h
  obtain ⟨ho,_,_,rot,_,_,_,low,_⟩ := id h
  obtain ⟨a,U,u,xa,aa⟩ := rot x
  obtain ⟨A,s,oa⟩ := se_begin h aa
  obtain ⟨_,ob⟩ := u.1 o
  have oo : U o o := se_pin h ((u.bridge.origin ob).mp ho) ▸ ob
  have r := via_bridge u.bridge s.toParallel
  have v : Generation.Parallel L (Reverse (Via U A)) :=
    ⟨r.onto,r.total,fun n l b => (r.compare n l b).symm⟩
  have xo : Reverse (Via U A) x o := ⟨o,a,oo,oa,xa⟩
  obtain ⟨b,yb⟩ := v.total y
  obtain ⟨_,m,ob⟩ := se_begin h ((low _).mp ((v.compare ni xo yb).mp p))
  exact ⟨_,via_motion v ni m,o,b,xo,ob,yb⟩

/-- Exchange the two readings, using the forward transformation
    on one axis and the inverse on the other. -/
def se_turn (Q D : X → X → Prop) (i x u : X) :=
  (∃ w, D x w ∧ Same Q i w u) ∧ (∃ w, D u w ∧ Same Q i w x)

theorem se_total (h : se_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u := by
  obtain ⟨a,b,ab,aa,_,xb⟩ := se_vertical h x
  obtain ⟨ho,ne,_,_,c,ei,oo,low,high,_⟩ := id h
  obtain ⟨z,xz⟩ := c.1 x
  obtain ⟨_,v,_,_,av,zv⟩ := se_vertical h z
  obtain ⟨_,m,oa⟩ := se_begin h aa
  obtain ⟨u,vu⟩ := m.total v
  obtain ⟨w,uw⟩ := c.1 u
  have au := (m.compare ne oa vu).mp ((high _).mpr av)
  exact ⟨u,⟨z,xz,link zv (m.along vu)⟩,w,uw,
    flip (link xb (c.bridge.same ei ab uw au))⟩

#print axioms se_pin
#print axioms se_live
#print axioms se_begin
#print axioms se_slide
#print axioms se_turn
#print axioms se_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
