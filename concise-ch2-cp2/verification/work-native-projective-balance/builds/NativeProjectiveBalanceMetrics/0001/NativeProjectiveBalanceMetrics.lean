import NativeProjectiveBalanceAnchor

/-! The ordered ratios only need a frame and its normalizing incidence.
On a partial table the occupied part of one column supplies this incidence.
Neither commutativity nor a completion of the table is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
open NativeIncidencePlane (Radial)
variable {X : Type} {K A : X → X → X → Prop} {e f o a b : X}

theorem frame_star (d : Frame K e f o) (anc : Anchor (KernelEdges K) e)
    (ra : Radial (KernelEdges K) e a) :
    Test K e o e a b ↔ Projective.star (KernelEdges K) e a b := by
  have p := d.spine
  apply d.test_iff.trans
  apply Iff.trans _ ((projective_star_iff p).trans (conjugate_iff p anc)).symm
  have line {j} (h : Adjoint (KernelEdges K) e f a j) :=
    line_pair p (.inl rfl) h (p.unit_left h.1)
  refine ⟨fun g => ?_,line⟩
  obtain ⟨_,h⟩ := adjoint_exists p ra
  exact pair_unique p (line h) g ▸ h

theorem frame_ratios (d : Frame K e f o) (anc : Anchor (KernelEdges K) e) (x y q t : X) :
    Ratios K e f o x y q t ↔ Projective.metric (KernelEdges K) e true x y q t := by
  have op := d.operations
  have val := d.shifted_test
  refine exists_congr fun w => and_congr
    (exists_congr fun u => and_congr (val x x u)
      (exists_congr fun v => and_congr (val y y v) (op.times u v w)))
    (exists_congr fun r => and_congr (op.inverse w r) (exists_congr fun a => ?_))
  apply (and_congr (val x y a) Iff.rfl).trans
  refine and_congr_right fun g => exists_congr fun b => and_congr ?_
    (exists_congr fun c => and_congr (op.times a b c)
      (and_congr (op.times c r t) (op.minus e t q)))
  obtain ⟨_,_,s⟩ := g
  exact frame_star d anc s.2.2.1

variable (d : Partial K e f o)
include d

theorem Partial.ratios (x y q t : X) :
    Ratios K e f o x y q t ↔ Projective.metric (KernelEdges K) e true x y q t :=
  frame_ratios d.1 d.anchor x y q t

theorem Partial.distance (x y q : X) :
    (∃ t, Ratios K e f o x y q t) ↔ ReadQ K x y q :=
  (exists_congr fun t => d.ratios x y q t).trans (d.readings.1 x y q).symm

theorem Partial.angle (x y t : X) :
    (∃ q, Ratios K e f o x y q t) ↔ ReadS K x y t :=
  (exists_congr fun q => d.ratios x y q t).trans (d.readings.2 x y t).symm

theorem Partial.projected : Projected K e f o A ↔ Reading K A := by
  have change {F G : X → X → X → Prop} (g : Agree F G) : Agree A F ↔ Agree A G :=
    ⟨fun r x y z => (r x y z).trans (g x y z),
     fun r x y z => (r x y z).trans (g x y z).symm⟩
  exact or_congr (change d.distance) (change d.angle)

theorem Partial.measurements (x y : X) :
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t := by
  obtain ⟨q,t,g,one⟩ := metric_value d.spine d.anchor x y
  refine ⟨q,t,(d.ratios x y q t).mpr g,?_,fun u v h => one u v ((d.ratios x y u v).mp h)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,s⟩ := g
  exact (d.1.operations.minus _ _ _).mpr s

#print axioms frame_star
#print axioms frame_ratios
#print axioms Partial.ratios
#print axioms Partial.distance
#print axioms Partial.angle
#print axioms Partial.projected
#print axioms Partial.measurements
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
