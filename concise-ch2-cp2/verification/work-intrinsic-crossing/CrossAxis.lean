import CrossBase

/- Diagonal crossings are the axial polar involution, with zero fixed.
   A nonzero axial point has no other radial direction. -/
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
variable {B : X → X → X} {d g k s : X}

theorem axial_ray (h : Three Q e f i) (rx : Radial Q e x)
    (nx : ¬ Origin Q x) (xy : Radial Q x y) : Radial Q e y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,rt,_,_,_,_,gx,_,mul,gy⟩ := (panel_of_three h).probe_scale nx xy
  obtain ⟨_,rfl⟩ := p.point_labels r (p.on_axis rx ho) gx
  obtain rfl := (p.full_rays r pr).single ((Basis.basic_of_three h).times_zero rt ho) mul
  exact (p.grid.strip _ _ _ ho gy).symm ▸ gy.1

theorem CrossAt.mate (b : CrossAt Q x x y) (h : Three Q e f i) (rx : Radial Q e x) :
    Mate Q e x y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases p.origin_split r rx with ox|nx
  · have oz := b.2.1 (fun t h => (ox t h).elim)
    exact ⟨rx,zero_axis oz,.inl ⟨ox,oz⟩⟩
  obtain ⟨_,_,hit⟩ := p.radial_hit r pr rx nx
  exact ⟨rx,axial_ray h rx nx (b.2.2 (fun _ => Iff.rfl)),.inr (b.1 _ hit hit).1⟩

theorem cross_double_live (h : Three Q e f i) (nx : ¬ Origin Q x) (dx : Plus Q e f x x u) :
    ¬ Origin Q u := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,two⟩ := p.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  exact (p.product_nonzero r pr (Profile.Cubic.double h two dx)).mpr ⟨h.two_nonzero two,nx⟩

#print axioms axial_ray
#print axioms CrossAt.mate
#print axioms cross_double_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
