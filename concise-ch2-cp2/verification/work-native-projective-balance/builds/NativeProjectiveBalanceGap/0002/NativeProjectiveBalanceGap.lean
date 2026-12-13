import NativeProjectiveBalanceRules

/-! The marked diagonal has a marked label. A different input on the same column gives the opposite of the unit, which cannot be marked. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

theorem negative_label (d : Datum K e f o) :
    ∃ x z, Radial (KernelEdges K) e x ∧ K x e z ∧ ¬ Projective.Mark (KernelEdges K) e z := by
  obtain ⟨p,a,_,labels⟩ := datum_iff.mp d
  have m := Seed.moves p.incidence p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨z,neg⟩ := m.solve p.origin one (zero_axis p.origin)
  have rz := ((add _ _ _).mpr neg).2.1
  have ze := m.commute p.origin neg
  obtain ⟨_,sq⟩ := p.product rz rz
  have eq := m.cancel p.origin (p.right_dist neg (p.unit_left rz) sq (p.times_zero_left rz)) ze
  obtain ⟨x,sum⟩ := m.solve p.origin one rz
  refine ⟨x,z,((add _ _ _).mpr sum).2.1,(labels x e z).mpr ?_,?_⟩
  · exact ⟨z,p.unit_form sum,e,(mul _ _ _).mpr (eq ▸ sq),(mul _ _ _).mpr (p.unit_left rz)⟩
  · exact fun mark => no_return p a mark ((add _ _ _).mpr ze) p.origin

theorem reference_mark (d : Datum K e f o) (k : K e e z) :
    Projective.Mark (KernelEdges K) e z := by
  have p := d.spine
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists p
  have test : Sample (KernelEdges K) e f K := ⟨⟨z,k⟩,d.2.2.1 e e⟩
  obtain rfl := ((sample_iff p two sq cu).mp test z).mp k
  have double := mark_add p (depth_unit p) (depth_unit p) two
  exact mark_mul p (mark_mul p double double sq) double cu

#print axioms negative_label
#print axioms reference_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
