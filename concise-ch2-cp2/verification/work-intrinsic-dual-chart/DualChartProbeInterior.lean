import RadialGrowthEntry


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


variable {s q n : X}

/-- Scaling by a real norm at least one cannot shrink the squared radius. -/
theorem dc_smaller (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sk : SquareValue Q e f k) (ge : NormBelow Q e f e k)
    (sc : ProjectiveScale Q e k u x) (ix : UnitInterior Q x) : UnitInterior Q u := by
  obtain ⟨q,_,uu,_⟩ := pair_value p u u
  have adj := norm_square_fixed p sk
  obtain ⟨v,kq⟩ := p.product sc.1 uu.1
  have xu := scale_pairing_left p sc uu kq
  obtain ⟨_,_,ux,_⟩ := pair_value p u x
  obtain rfl := adjoint_unique p (pair_hermitian p xu ux)
    (adj.product p (pair_hermitian p uu uu) kq (ab kq))
  obtain ⟨w,kv⟩ := p.product sc.1 (product_axis kq)
  have xx := scale_pairing_left p sc ux kv
  have sq := diagonal_square p anc uu
  have sv := square_product p (unit_central ab) sk sq kq
  have qv := norm_mul p (unit_central ab) sq (p.unit_right uu.1) (ab kq) ge
  have vw := norm_mul p (unit_central ab) sv (p.unit_right (product_axis kq)) (ab kv) ge
  have qw := norm_trans p anc qv vw
  obtain ⟨le,ne⟩ := (unit_less p anc xx).mp ix
  exact (unit_less p anc uu).mpr ⟨norm_trans p anc qw le,fun eq =>
    ne (norm_antisymm p le (eq ▸ qw))⟩

/-- Obtain an interior preimage at any scale of the form 1 plus a norm. -/
theorem dc_shrink (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x)
    (sj : SquareValue (Links K) e f j) (sum : Plus (Links K) e f j e k) :
    ∃ u, ProjectiveScale (Links K) e k u x ∧ UnitInterior (Links K) u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have se := unit_square p
  have ej := (Seed.moves p.incidence p.moves).commute p.origin sum
  have sk := square_sum p anc se sj ej
  have nk := norm_sum_live p se sj p.unit ej
  obtain ⟨_,m⟩ := script_sign_linked_scale r sum.1 nk
  obtain ⟨u,s⟩ := m.1.2.1 x
  exact ⟨u,s,dc_smaller p anc ab sk ⟨_,sj,ej⟩ s ix⟩

#print axioms dc_smaller
#print axioms dc_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
