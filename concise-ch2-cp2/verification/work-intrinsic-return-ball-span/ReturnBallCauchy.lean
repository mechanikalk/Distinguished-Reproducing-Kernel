import ReturnProdLine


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

/-- For a point y in the open unit ball, pairing against y can only
    decrease the squared radius. The Gram determinant is the represented
    norm separating the squared pairing from the product of radii. -/
theorem bs_cauchy_bound (s : Start Q e f o) (iy : UnitInterior Q y)
    (pair : Projective.pairing Q e x y z) :
    ∃ a v, Projective.pairing Q e x x a ∧ Projective.pairing Q e z z v ∧
      NormBelow Q e f v a := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  obtain ⟨a,ra,xx,_⟩ := pair_value p x x
  obtain ⟨b,rb,yy,_⟩ := pair_value p y y
  obtain ⟨d,rd,yx,_⟩ := pair_value p y x
  have zd := pair_hermitian p pair yx
  obtain ⟨_,ab⟩ := p.product ra rb
  obtain ⟨v,zv⟩ := p.product zd.radial rd
  have zz := line_pair p zd.radial zd zv
  have gap := gap_determinant p s.from_contact nc xx yy pair yx ab zv
  have be := ((unit_less p s.from_contact yy).mp iy).1
  have le := norm_mul p nc (diagonal_square p s.from_contact xx) ab (p.unit_right ra) be
  exact ⟨a,v,xx,zz,norm_trans p s.from_contact gap le⟩

theorem bs_cauchy_inner (s : Start Q e f o) (ix : UnitInterior Q x) (iy : UnitInterior Q y)
    (pair : Projective.pairing Q e x y z) : UnitInterior Q z := by
  obtain ⟨_,_,xx,zz,va⟩ := bs_cauchy_bound s iy pair
  have p := s.1.spine
  obtain ⟨ae,ne⟩ := (unit_less p s.from_contact xx).mp ix
  have ve := norm_strict_right p s.from_contact va (lub_lt s ae ne)
  exact (unit_less p s.from_contact zz).mpr ⟨lub_le s ve,ve.2⟩

theorem bs_cauchy (_h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (_r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) (iy : UnitInterior (Links K) y)
    (pair : Projective.pairing (Links K) e x y z) : UnitInterior (Links K) z :=
  bs_cauchy_inner s ix iy pair

#print axioms bs_cauchy_bound
#print axioms bs_cauchy_inner
#print axioms bs_cauchy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
