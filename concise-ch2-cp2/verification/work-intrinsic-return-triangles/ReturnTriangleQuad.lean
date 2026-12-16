import ReturnTriangleJoint


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Every measured pair supplies complementary readings, for either sign. -/
theorem tg_quad_sum (s : Start Q e f o) (b : Bool) (m : Projective.metric Q e b x y q t) :
    Plus Q e f t q e := by
  have p := s.1.spine
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,add⟩ := m
  exact (p.incidence.projective_plus p.moves _ _ _).mp add

/-- Equality of quadrance and equality of spread describe the same pairs
    even on the partial hyperbolic domain. Both sides require witnesses. -/
theorem tg_quad_iff (s : Start Q e f o) (b : Bool) :
    (∃ q, Projective.quadrance Q e b x y q ∧ Projective.quadrance Q e b u v q) ↔
      tg_side Q e b x y u v := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨q,⟨i,xy⟩,j,uv⟩
    have l := g.commute p.origin (tg_quad_sum s b xy)
    have r := g.commute p.origin (tg_quad_sum s b uv)
    obtain rfl := g.cancel p.origin l r
    exact ⟨i,⟨q,xy⟩,q,uv⟩
  rintro ⟨i,⟨q,xy⟩,r,uv⟩
  obtain rfl := g.cancel p.origin (tg_quad_sum s b xy) (tg_quad_sum s b uv)
  exact ⟨q,⟨i,xy⟩,i,uv⟩

/-- Two compact radial quadrances and both signed edge quadrances fix
    both kernel labels up to the same reversal of the ordered pair. -/
theorem tg_quad_labels (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : ∃ q, Projective.quadrance Q e true o x q ∧ Projective.quadrance Q e true o u q)
    (r : ∃ q, Projective.quadrance Q e true o y q ∧ Projective.quadrance Q e true o v q)
    (pos : ∃ q, Projective.quadrance Q e true x y q ∧ Projective.quadrance Q e true u v q)
    (neg : ∃ q, Projective.quadrance Q e false x y q ∧ Projective.quadrance Q e false u v q) :
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z)) := by
  obtain ⟨_,s⟩ := ev_forward (rf_forward h).1
  exact tg_labels h obs ((tg_quad_iff s true).mp l) ((tg_quad_iff s true).mp r)
    ((tg_quad_iff s true).mp pos) ((tg_quad_iff s false).mp neg)

#print axioms tg_quad_sum
#print axioms tg_quad_iff
#print axioms tg_quad_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
