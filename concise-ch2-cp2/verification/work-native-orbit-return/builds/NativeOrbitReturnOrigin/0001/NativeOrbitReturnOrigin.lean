import NativeOrbitReturnFixed

/-! The joint symmetry conditions and an occupied exact return force the incidence origin and its constant output row. -/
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

def OrbitMarks (K : X → X → X → Prop) (e f o : X) :=
  o ≠ e ∧ (∃ x, TableCentre K x) ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f

theorem OrbitEquation.centre (g : OrbitEquation K e f o) (s : Productive K e f o)
    (m : OrbitMarks K e f o) : TableCentre K o := by
  obtain ⟨ne,⟨_,c⟩,r,a,w⟩ := m
  exact g.fixed_unique s ne r a w c ▸ c

theorem OrbitEquation.origin (g : OrbitEquation K e f o) (s : Productive K e f o)
    (m : OrbitMarks K e f o) : Origin (Links K) o := by
  have c := g.centre s m
  obtain ⟨ne,_,r,a,w⟩ := m
  obtain ⟨_,slide,oe⟩ := s.slides
  have no := fixed_self c a w (g.thin s) ne (slide.along oe)
  have gap := fixed_omitted c w (g.apart s ne)
  intro x hit
  obtain ⟨y,⟨_,d,xy⟩,v⟩ := a x
  have hy := ((Transport.links d).edge (c _ d) xy).mp hit
  rcases r.1 y v with rfl|⟨_,_,p,ey⟩
  · exact no.1 hy
  have same := fixed_pair (fixed_aligned a c) r gap p.swap
  exact no.2 ((p.swap.link same ey).mpr hy)

theorem OrbitEquation.constant (g : OrbitEquation K e f o) (s : Productive K e f o)
    (m : OrbitMarks K e f o) : ConstantRow K o e :=
  s.constant_any (g.origin s m) m.2.2.2.1 (fun x y z => (g.read x y z).mpr)

theorem OrbitEquation.returns (g : OrbitEquation K e f o) (live : Populated K)
    (m : OrbitMarks K e f o) : ReturnsAt K e f o := by
  have s := g.productive.mp live
  exact ⟨⟨g.constant s m,g.origin s m,m.2.2⟩,g⟩

theorem ReturnsAt.orbit_marks (r : ReturnsAt K e f o) : OrbitMarks K e f o := by
  have c : TableCentre K o := fun _ d => r.spine.bridge_pin (Transport.links d)
  exact ⟨fun eq => r.active (eq ▸ r.1.2.1),⟨o,c⟩,r.1.2.2⟩

theorem orbit_equation_iff :
    ReturnsAt K e f o ↔ Populated K ∧ OrbitMarks K e f o ∧ OrbitEquation K e f o :=
  ⟨fun r => ⟨r.1.populated,r.orbit_marks,r.2⟩,fun h => h.2.2.returns h.1 h.2.1⟩

#print axioms OrbitMarks
#print axioms OrbitEquation.centre
#print axioms OrbitEquation.origin
#print axioms OrbitEquation.constant
#print axioms OrbitEquation.returns
#print axioms ReturnsAt.orbit_marks
#print axioms orbit_equation_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
