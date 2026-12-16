import RowsRebuild

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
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

theorem rows_local_return :
    ReturnsAt K e f o ↔
      let Q := fun x y => K x y o
      Spine Q e f o ∧ Agree K (Rebuild Q e f o) ∧
        ∀ y b, Grid Q e f b e y → ∃ u, ∀ x, Q x y → Area Q e f u x e := by
  constructor
  · intro r
    obtain ⟨p,anc,ab,ag⟩ := rows_rebuild_zero r
    refine ⟨p,ag,?_⟩
    intro y _ _
    obtain ⟨u,h⟩ := (rows_area_full p anc ab).2 y
    exact ⟨u,fun x => (h x).mp⟩
  rintro ⟨p,ag,cols⟩
  have anchor := rows_rebuild_contact p (fun v => (ag v e o).mpr)
  exact rows_rebuild_return p anchor (rows_area_commutes p anchor cols) ag

theorem rows_local_expansion :
    ReturnsAt K e f o ↔
      let Q := fun x y => K x y o
      Spine Q e f o ∧ Release.Expands K (Rebuild Q e f o) ∧
        ∀ y b, Grid Q e f b e y → ∃ u, ∀ x, Q x y → Area Q e f u x e := by
  constructor
  · intro r
    obtain ⟨p,ag,cols⟩ := rows_local_return.mp r
    exact ⟨p,Release.expands (datum_full r.datum) ag,cols⟩
  rintro ⟨p,g,cols⟩
  exact rows_local_return.mpr ⟨p,(Release.recover g).1,cols⟩

theorem rows_whole :
    WholeComparison K ↔ ∃ e f o,
      let Q := fun x y => K x y o
      Spine Q e f o ∧ Release.Expands K (Rebuild Q e f o) ∧
        ∀ y b, Grid Q e f b e y → ∃ u, ∀ x, Q x y → Area Q e f u x e := by
  refine comparison_one.trans ?_
  constructor
  · rintro ⟨e,f,o,r⟩
    exact ⟨e,f,o,rows_local_expansion.mp r⟩
  rintro ⟨e,f,o,r⟩
  exact ⟨e,f,o,rows_local_expansion.mpr r⟩

theorem rows_fold (r : ReturnsAt K e f o) :
    let T := Rebuild (fun x y => K x y o) e f o
    let U := Rebuild (fun x y => T x y o) e f o
    ReturnsAt T e f o ∧ WholeComparison T ∧ IntrinsicChart T e f o ∧ PointLogic T ∧
      Agree K T ∧ Agree T U ∧ Release.Expands K T ∧ Release.Expands T U := by
  intro T U
  obtain ⟨p,anc,ab,ag⟩ := rows_rebuild_zero r
  have s : ReturnsAt T e f o := rows_rebuild_return p anc ab (fun _ _ _ => Iff.rfl)
  have again := (rows_rebuild_zero s).2.2.2
  exact ⟨s,comparison_one.mpr ⟨_,_,_,s⟩,s.source.intrinsic_chart,s.source.point_logic,
    ag,again,Release.expands (datum_full r.datum) ag,Release.expands (datum_full s.datum) again⟩

#print axioms rows_local_return
#print axioms rows_local_expansion
#print axioms rows_whole
#print axioms rows_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
