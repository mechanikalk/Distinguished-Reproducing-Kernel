import NativeOrbitReturnRebuild
import NativeOrbitReturnHalf

/-! Before selecting any degree, half turn is a symmetry of the entire relational state. The centre and the label of its constant row are independent of the choice of marks. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem OrbitSource.half (s : OrbitSource K e f o) :
    Transport K (HalfTurn (Links K)) := by
  have p := s.site.2.2
  have h := half_turn p
  have a : ProbeSymmetry (Links K) (HalfTurn (Links K)) := by
    refine ⟨h.1.total,h.1.onto,?_⟩
    intro x y u v hx hy
    obtain ⟨_,_,g,_⟩ := pair_value p x y
    exact (probe_equal p g ((negate_pairing p ((half_iff p _ _).mp hx)
      ((half_iff p _ _).mp hy) _).mp g)).mpr rfl
  exact a.coupled.lift s.self_read (s.1.1.addresses s.self_read)

theorem OrbitSource.half_pair (s : OrbitSource K e f o) :
    LinkedPair K (HalfTurn (Links K)) (HalfTurn (Links K)) := by
  have p := s.site.2.2
  have h := half_turn p
  have zero := (half_iff p o o).mpr ((sum_laws p).reversible.zero p.origin o).1
  have m : LineMotion (Links K) (HalfTurn (Links K)) :=
    ⟨h.1.total,h.1.onto,fun k => total_aligned p h.1 zero k⟩
  exact ⟨m,m,fun a b z => ⟨s.half.2.2 a b z,s.half.2.2 b a z⟩⟩

theorem OrbitSource.moving (s : OrbitSource K e f o) :
    ∃ y, Partner K e y ∧ ¬ SameRow (Links K) e y := by
  obtain ⟨y,m⟩ := s.half.1 e
  have p := s.site.2.2
  exact ⟨_,⟨_,_,s.half_pair,m⟩,fun r => p.unit ((half_fixed p m r).symm ▸ p.origin)⟩

theorem OrbitSource.fixed (s : OrbitSource K e f o) (x : X) :
    (TableCentre K x ↔ x=o) ∧ (RowStill K x ↔ x=o) ∧ (Origin (Links K) x ↔ x=o) := by
  have p := s.site.2.2
  have fixed : TableCentre K x ↔ x=o :=
    ⟨fun c => half_fixed p (c _ s.half) (fun _ => Iff.rfl),
      fun eq _ d => eq.symm ▸ p.bridge_pin (Transport.links d)⟩
  refine ⟨fixed,⟨?_,?_⟩,p.pin,fun eq => eq.symm ▸ p.origin⟩
  · intro r
    obtain ⟨_,m⟩ := s.half.1 x
    exact half_fixed p m (r _ ⟨_,_,s.half_pair,m⟩)
  rintro rfl _ ⟨_,_,m,k⟩
  have z := (m.zero k).mp p.origin
  exact fun t => ⟨fun h => (p.origin t h).elim,fun h => (z t h).elim⟩

theorem OrbitSource.label (s : OrbitSource K e f o) (z : X) :
    ConstantRow K o z ↔ z=e := by
  have p := s.site.2.2
  refine ⟨fun k => ?_,fun eq => eq.symm ▸ s.site.1.1⟩
  have a := (s.diagonal.1.unit_constant z).mp k
  exact p.axis (.inl rfl) (fun t =>
    ((Transport.links s.self_read.motion).edge (.inl a) (variation_self K e f t)).symm)

theorem OrbitSource.marks (s : OrbitSource K e f o) (r : OrbitSource K a b k) :
    k=o ∧ a=e := by
  obtain rfl := s.site.2.2.pin r.site.2.2.origin
  exact ⟨rfl,(s.label a).mp r.site.1.1⟩

#print axioms OrbitSource.half
#print axioms OrbitSource.half_pair
#print axioms OrbitSource.moving
#print axioms OrbitSource.fixed
#print axioms OrbitSource.label
#print axioms OrbitSource.marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
