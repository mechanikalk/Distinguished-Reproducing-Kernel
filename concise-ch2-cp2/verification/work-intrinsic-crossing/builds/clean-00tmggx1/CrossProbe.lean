import CrossPointwise

/- The repeated vertical mark crosses at the negative unit height. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

variable {g : X}

theorem cross_probe (h : Three Q e f i) (opp : Opposite Q e f e j) (ho : Origin Q o)
    (d : CrossAt Q f f g) : Grid Q e f o j g := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ne := p.unit_from_reflection r
  have gf := p.mark_from_projection pr ne ho
  obtain ⟨_,hz,sum⟩ := id opp
  have rj := ((p.vertical hz).mpr sum).axes.2.1
  have ej := (h.symmetric _ _).mpr (((p.conj_unit r).2.2 j rj).mpr
    ⟨j,p.times_one r rj,opp⟩)
  obtain ⟨_,gt⟩ := p.make o j (zero_axis ho) rj
  have ft := (height_probe h ho gf gt).mp ej
  have fg := (d.1 _ ft ft).1
  obtain ⟨_,_,gg⟩ := p.grid.cover g
  obtain rfl := (panel_of_three h).vertical_axis ho gf ne gg (d.2.2 (fun _ => Iff.rfl))
  have eq := polar_single h gf.2.1 gg.2.1 rj ((height_probe h ho gf gg).mpr fg) ej
  exact eq ▸ gg

theorem cross_probe_self (h : Three Q e f i) (opp : Opposite Q e f e j) (ho : Origin Q o)
    (d : Grid Q e f o j g) : CrossAt Q f f g := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have gf := p.mark_from_projection pr (p.unit_from_reflection r) ho
  have ej := (h.symmetric _ _).mpr (((p.conj_unit r).2.2 j d.2.1).mpr
    ⟨j,p.times_one r d.2.1,opp⟩)
  have fg := (height_probe h ho gf d).mp ej
  refine ⟨fun _ _ _ => ⟨fg,fg⟩,fun no => False.elim (no g fg fg),fun _ => .inr ?_⟩
  rintro ⟨t,ft,gt⟩
  obtain ⟨_,_,grid⟩ := p.grid.cover t
  have te := (height_probe h ho grid gf).mpr ((h.symmetric _ _).mp ft)
  have tj := (height_probe h ho grid d).mpr ((h.symmetric _ _).mp gt)
  have eq := polar_single h grid.2.1 gf.2.1 d.2.1 te tj
  obtain ⟨_,hz,sum⟩ := id opp
  exact h.two_nonzero (eq.symm ▸ sum) hz

#print axioms cross_probe
#print axioms cross_probe_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
