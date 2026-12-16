import NativeRelationalFrameNames

/-! Axial equality is decided by splitting the difference at the origin.
Recognition rules out complete silence on the observable set for any
nonzero axial point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x y : X}

theorem axis_decision (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    x=y ∨ x≠y :=
  axis_split p rx ry

theorem weak_seen (p : Spine (KernelEdges K) e f o) (r : Recognizes K e o)
    (rx : Radial (KernelEdges K) e x) (nx : ¬ Origin (KernelEdges K) x) :
    ¬ ¬ ∃ t, Seen K e o t ∧ KernelEdges K x t := by
  intro miss
  have eq := r x o rx (zero_axis p.origin) (fun t v =>
    ⟨fun g => (miss ⟨t,v,g⟩).elim,fun g => (p.origin t g).elim⟩)
  exact nx (eq.symm ▸ p.origin)

#print axioms axis_decision
#print axioms weak_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
