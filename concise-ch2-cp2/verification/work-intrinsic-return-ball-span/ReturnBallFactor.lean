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


/-- Choose the squared radius of the second factor halfway between
    the squared radius of z and the unit. Its positive square root
    is self-adjoint, so division gives the required first factor. -/
theorem bs_factor (h : rf_law Q e o) (s : Start Q e f o)
    (rz : Radial Q e z) (inside : UnitInterior Q z) :
    ∃ x y, Radial Q e x ∧ Radial Q e y ∧
      UnitInterior Q x ∧ UnitInterior Q y ∧ Projective.pairing Q e x y z := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have anc := s.from_contact
  obtain ⟨a,_,zz,_⟩ := pair_value p z z
  obtain ⟨ae,ne⟩ := (unit_less p anc zz).mp inside
  have sa := diagonal_square p anc zz
  obtain ⟨t,_,ft,at',te,_⟩ := dy_middle s (norm_square_fixed p sa) (adjoint_unit p)
    (lub_lt s ae ne)
  have ot := norm_strict_right p anc (lub_nonneg s sa) at'
  have st := lub_cone s (lub_le s ot)
  have nt := lub_live s ot
  obtain ⟨y,sy,yy⟩ := ge_root h s st
  have fy := norm_square_fixed p sy
  have ny := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr yy) nt).1
  obtain ⟨x,rx,xy,_⟩ := p.divide_right fy.1 ny rz
  obtain ⟨c,xc⟩ := adjoint_exists p rx
  obtain ⟨b,xx⟩ := p.product rx xc.1
  obtain ⟨_,cy⟩ := p.product xc.1 fy.1
  obtain ⟨_,bt⟩ := p.product (product_axis xx) ft.1
  have zz' := line_pair p rz (xc.product p fy xy (ab cy)) (product_rectangle p ab xy cy xx yy bt)
  have ba := pair_unique p zz' zz
  have tb := ab (ba ▸ bt : Times Q e f b t a)
  have be := (norm_mul_iff p (unit_central ab) st nt tb (p.unit_right ft.1)).mp (lub_le s at')
  have bn : b ≠ e := fun eq => at'.2
    (p.incidence.rays.single (eq ▸ tb : Times Q e f t e a) (p.unit_right ft.1))
  exact ⟨x,y,rx,fy.1,(unit_less p anc (line_pair p rx xc xx)).mpr ⟨be,bn⟩,
    (unit_less p anc (line_pair p fy.1 fy yy)).mpr ⟨lub_le s te,te.2⟩,line_pair p rx fy xy⟩

#print axioms bs_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
