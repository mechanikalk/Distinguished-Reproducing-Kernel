import PolarHeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

open SectionBalance SectionLimit Temperature
open NativeIncidencePlane (Power)
variable {X : Type} {K : X → X → X → Prop} {P : X → X → Prop} {S : X → F → Prop}
variable {e f o l m n i j k v r p : X}

theorem polar_heat_cone (sp : Spine P e f o) (s : rows_graph_axis P e f S) (sl : S l a) :
    SquareValue P e f l ↔ Cone a := by
  constructor
  · rintro ⟨x,y,adj,pr⟩
    obtain ⟨t,st⟩ := (s.1 x).mp adj.radial
    have sy := (rows_graph_arithmetic sp s st st y).2.2.mp adj
    exact ⟨t,rows_graph_single sp s ((rows_graph_arithmetic sp s st sy l).2.1.mp pr) sl⟩
  rintro ⟨t,rfl⟩
  obtain ⟨x,sx⟩ := s.2.1 t
  obtain ⟨y,sy⟩ := s.2.1 (t†)
  exact ⟨x,y,(rows_graph_arithmetic sp s sx sx y).2.2.mpr sy,
    (rows_graph_arithmetic sp s sx sy l).2.1.mpr sl⟩

theorem polar_heat_sq (sp : Spine P e f o) (s : rows_graph_axis P e f S) (sl : S l a) :
    Power P e f l 2 m ↔ S m (a*a) := by
  have radial := (s.1 l).mpr ⟨_,sl⟩
  constructor
  · rintro ⟨v,⟨d,⟨_,rfl⟩,mul⟩,pr⟩
    obtain rfl := sp.incidence.rays.single mul (sp.unit_left radial)
    exact (rows_graph_arithmetic sp s sl sl _).2.1.mp pr
  intro sm
  exact ⟨l,⟨e,⟨radial,rfl⟩,sp.unit_left radial⟩,(rows_graph_arithmetic sp s sl sl m).2.1.mpr sm⟩

theorem polar_heat_cube (sp : Spine P e f o) (s : rows_graph_axis P e f S) (sl : S l a) :
    Power P e f l 3 m ↔ S m (a*a*a) := by
  constructor
  · rintro ⟨v,pow,pr⟩
    exact (rows_graph_arithmetic sp s ((polar_heat_sq sp s sl).mp pow) sl _).2.1.mp pr
  intro sm
  obtain ⟨v,sv⟩ := s.2.1 (a*a)
  exact ⟨v,(polar_heat_sq sp s sl).mpr sv,(rows_graph_arithmetic sp s sv sl _).2.1.mpr sm⟩

theorem polar_heat_response (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S)
    (dx : rows_graph_plane (Links K) e f S l x) :
    (∃ w, Response K e f l 3 2 w) ↔
    let d := (compactPoint x x).1
    ∃ w : F, Cone w ∧ d*d*d*(w*w)=𝟙 := by
  have sp := law.spine
  have se := rows_graph_unit sp s
  let d := (compactPoint x x).1
  constructor
  · rintro ⟨w,hw,j,i,k,cell,pow,sq,bal⟩
    have sj := (rows_graph_tables law s dx dx j).1.mp cell
    have si := (polar_heat_cube sp s sj).mp pow
    have rw : Radial (Links K) e w := by
      obtain ⟨_,_,_,pr⟩ := hw
      exact NativeIncidenceDiagram.PencilMoves.product_axis pr
    obtain ⟨v,sv⟩ := (s.1 w).mp rw
    have sk := (polar_heat_sq sp s sv).mp sq
    exact ⟨v,(polar_heat_cone sp s sv).mp hw,rows_graph_single sp s
      ((rows_graph_arithmetic sp s si sk e).2.1.mp bal) se⟩
  rintro ⟨v,hv,eq⟩
  obtain ⟨w,sw⟩ := s.2.1 v
  obtain ⟨j,sj⟩ := s.2.1 d
  obtain ⟨i,si⟩ := s.2.1 (d*d*d)
  obtain ⟨k,sk⟩ := s.2.1 (v*v)
  exact ⟨w,(polar_heat_cone sp s sw).mpr hv,j,i,k,(rows_graph_tables law s dx dx j).1.mpr sj,
    (polar_heat_cube sp s sj).mpr si,(polar_heat_sq sp s sw).mpr sk,
    (rows_graph_arithmetic sp s si sk e).2.1.mpr (eq.symm ▸ se)⟩

#print axioms polar_heat_cone
#print axioms polar_heat_sq
#print axioms polar_heat_cube
#print axioms polar_heat_response
end Concise.FieldModel.PolarLift
