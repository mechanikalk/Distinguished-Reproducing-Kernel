import NativeIntrinsicBitsContact

/-! Use the additive slide and the role of the unit to recover both measurements, the signed scalar operations, and inverses by linked motion. The two-sign comparison is absent. -/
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

open NativeIncidencePlane (Inverse)

theorem OrbitSource.chart_measurements (h : OrbitSource K e f o) : DirectMeasurements (Links K) e f o := by
  have p := h.site.2.2
  obtain ⟨a,c⟩ := h.unsigned
  have zero (q : X) : q=o ↔ Origin (Links K) q := ⟨fun eq => eq.symm ▸ p.origin,p.pin⟩
  exact ⟨ray_domain p,fun _ _ _ _ g => ⟨ray_flip p c g,ray_zero_iff p a c g,
    (ray_perpendicular p g).2,fun _ => ray_change p c g,fun _ _ => ray_single p g⟩,
    fun x y => ⟨side_unique p x y,fun q g => ⟨(side_reverse p).mp g,
      (zero q).trans (side_zero p g)⟩⟩,
    fun x y z => ⟨vertex_domain p x y z,fun _ _ _ _ => vertex_single p c⟩,
    fun _ _ _ _ _ _ _ _ _ => vertex_spread_law p c,
    fun _ _ _ _ _ _ _ => vertex_pythagoras p⟩

theorem OrbitSource.chart_operations (h : OrbitSource K e f o) : DirectOperations (Links K) e f := by
  have p := h.site.2.2
  obtain ⟨a,c⟩ := h.unsigned
  exact ⟨shear_arithmetic p a c,side_present p a,perpendicular_sum p a,
    scaled_product p a c,side_add p a,side_mul p a c⟩

theorem OrbitSource.chart_inverse_pairing (s : OrbitSource K e f o)
    (m : LinkedPair K M N) (nb : N e b) (my : M y e) :
    SymmetryPairing K e e b y := by
  have p := s.site.2.2
  have mo := m.fixes p.origin p.pin
  have no := m.swap.fixes p.origin p.pin
  have rb := p.parallel_axis m.swap.parallel no (.inl rfl) nb
  refine ⟨p.parallel_axis (parallel_reverse m.parallel) mo (.inl rfl) my,?_⟩
  intro _ _ t u a at' au
  have tb := p.parallel_product a.parallel (a.fixes p.origin p.pin) at' rb au
  exact (m.link my (p.parallel_at m.swap.parallel no nb (s.unsigned.2 tb))).symm

theorem OrbitSource.chart_inverse_product (s : OrbitSource K e f o) (x y : X) :
    SymmetryInverse K e x y ↔ SymmetryProduct K e o x y e := by
  obtain ⟨w,_,p⟩ := s.site
  constructor
  · rintro ⟨M,N,b,m,mx,nb,h⟩
    obtain ⟨v,mv⟩ := m.1.2.1 e
    have pair := axis_pairing p w.2.2.1 e b
    have eq := pair_unique p ((pair y).mp h) ((pair v).mp (s.chart_inverse_pairing m nb mv))
    exact ⟨h.1,.inr ⟨M,N,m,mx,eq.symm ▸ mv⟩⟩
  rintro ⟨_,⟨_,eq⟩|⟨M,N,m,mx,my⟩⟩
  · exact (p.unit (eq.symm ▸ p.origin)).elim
  obtain ⟨b,nb⟩ := m.2.1.1 e
  exact ⟨M,N,b,m,mx,nb,s.chart_inverse_pairing m nb my⟩

theorem OrbitSource.chart_inverse_value (s : OrbitSource K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) :
    ∃ y, Radial (Links K) e y ∧ ¬ Origin (Links K) y ∧
      SymmetryInverse K e x y ∧ SymmetryInverse K e y x ∧
      ∀ z, SymmetryInverse K e x z ∨ SymmetryInverse K e z x → z=y := by
  obtain ⟨w,_,p⟩ := s.site
  have inv (a b : X) : SymmetryInverse K e a b ↔ Inverse (Links K) e f a b :=
    (s.chart_inverse_product a b).trans (axis_product p w.2.2.1 a b e)
  obtain ⟨y,ry,ny,l,r,k⟩ := p.two_sided_inverse rx nx
  exact ⟨y,ry,ny,(inv x y).mpr l,(inv y x).mpr r,
    fun z h => k z (h.imp (inv x z).mp (inv z x).mp)⟩

#print axioms OrbitSource.chart_measurements
#print axioms OrbitSource.chart_operations
#print axioms OrbitSource.chart_inverse_pairing
#print axioms OrbitSource.chart_inverse_product
#print axioms OrbitSource.chart_inverse_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
