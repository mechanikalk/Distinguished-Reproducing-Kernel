import NativeOrbitReturnRebuild

/-! A preimage of the unit on the first leg gives the pairing with the second leg's unit image. Commutation on the axis lets each paired test read that preimage directly. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Inverse)

variable {X : Type} {K : X → X → X → Prop} {e f o x y b : X}
variable {M N : X → X → Prop}

theorem OrbitSource.inverse_pairing (s : OrbitSource K e f o)
    (m : LinkedPair K M N) (nb : N e b) (my : M y e) :
    SymmetryPairing K e e b y := by
  have p := s.site.2.2
  have mo := m.fixes p.origin p.pin
  have no := m.swap.fixes p.origin p.pin
  have rb := p.parallel_axis m.swap.parallel no (.inl rfl) nb
  refine ⟨p.parallel_axis (parallel_reverse m.parallel) mo (.inl rfl) my,?_⟩
  intro _ _ t u a at' au
  have tb := p.parallel_product a.parallel (a.fixes p.origin p.pin) at' rb au
  exact (m.link my (p.parallel_at m.swap.parallel no nb (s.diagonal.order tb))).symm

theorem OrbitSource.inverse_product (s : OrbitSource K e f o) (x y : X) :
    SymmetryInverse K e x y ↔ SymmetryProduct K e o x y e := by
  obtain ⟨w,_,p⟩ := s.site
  constructor
  · rintro ⟨M,N,b,m,mx,nb,h⟩
    obtain ⟨v,mv⟩ := m.1.2.1 e
    have pair := axis_pairing p w.2.2.1 e b
    have eq := pair_unique p ((pair y).mp h) ((pair v).mp (s.inverse_pairing m nb mv))
    exact ⟨h.1,.inr ⟨M,N,m,mx,eq.symm ▸ mv⟩⟩
  rintro ⟨_,⟨_,eq⟩|⟨M,N,m,mx,my⟩⟩
  · exact (p.unit (eq.symm ▸ p.origin)).elim
  obtain ⟨b,nb⟩ := m.2.1.1 e
  exact ⟨M,N,b,m,mx,nb,s.inverse_pairing m nb my⟩

theorem OrbitSource.inverse_value (s : OrbitSource K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) :
    ∃ y, Radial (Links K) e y ∧ ¬ Origin (Links K) y ∧
      SymmetryInverse K e x y ∧ SymmetryInverse K e y x ∧
      ∀ z, SymmetryInverse K e x z ∨ SymmetryInverse K e z x → z=y := by
  obtain ⟨w,_,p⟩ := s.site
  have inv (a b : X) : SymmetryInverse K e a b ↔ Inverse (Links K) e f a b :=
    (s.inverse_product a b).trans (axis_product p w.2.2.1 a b e)
  obtain ⟨y,ry,ny,l,r,k⟩ := p.two_sided_inverse rx nx
  exact ⟨y,ry,ny,(inv x y).mpr l,(inv y x).mpr r,
    fun z h => k z (h.imp (inv x z).mp (inv z x).mp)⟩

#print axioms OrbitSource.inverse_pairing
#print axioms OrbitSource.inverse_product
#print axioms OrbitSource.inverse_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
