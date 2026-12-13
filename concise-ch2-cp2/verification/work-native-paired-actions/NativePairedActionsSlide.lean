import NativePairedActionsMove

/-! Transport the corner comparison for zero plus y by the slide taking the origin to x. Its image identifies the axial sum x plus y. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

def ShiftBy (Q : X → X → Prop) (e f o x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∃ M, Slide Q f M ∧ M o x ∧ M y z

theorem shift_sum (p : Spine Q e f o) (h : ShiftBy Q e f o x y z) : Plus Q e f x y z := by
  obtain ⟨rx,ry,M,m,ox,yz⟩ := h
  have rz := (p.low z).mpr (link ((p.low y).mp ry) (m.along yz))
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,w,k,⟨_,_,ow,d,j,cd,rj,yj,wj⟩,ck,wy⟩ :=
    ops.commute p.origin (ops.plus_zero ry p.origin)
  obtain ⟨v,wv⟩ := m.total w
  have gv : Grid Q e f x y v := ⟨rx,ry,(m.compare p.unit ox wv).mp ow,
    d,j,cd,rj,yj,link (flip (m.along wv)) wj⟩
  exact ⟨rz,v,k,gv,ck,(m.compare (p.diagonal ck).1 wv yz).mp wy⟩

theorem shift_iff (p : Spine Q e f o) : ShiftBy Q e f o x y z ↔ Plus Q e f x y z := by
  refine ⟨shift_sum p,fun h => ?_⟩
  obtain ⟨rx,ry,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr h
  obtain ⟨M,m,ox⟩ := p.axis_slide rx
  obtain ⟨v,yv⟩ := m.total y
  have s : ShiftBy Q e f o x y v := ⟨rx,ry,M,m,ox,yv⟩
  exact p.incidence.single p.moves (shift_sum p s) h ▸ s

#print axioms ShiftBy
#print axioms shift_sum
#print axioms shift_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
