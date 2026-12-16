import ReturnBallBase
import ReturnBallFactor
import ReturnBallTrace
import ReturnBallCauchy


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

theorem bs_pair_range (h : rf_law Q e o) (s : Start Q e f o) (z : X) :
    (∃ x y, UnitInterior Q x ∧ UnitInterior Q y ∧ Projective.pairing Q e x y z) ↔
      Radial Q e z ∧ UnitInterior Q z := by
  constructor
  · rintro ⟨x,y,ix,iy,pair⟩
    obtain ⟨_,rz,_,only⟩ := pair_value s.1.spine x y
    exact ⟨only _ pair ▸ rz,bs_cauchy_inner s ix iy pair⟩
  rintro ⟨rz,iz⟩
  obtain ⟨x,y,_,_,ix,iy,pair⟩ := bs_factor h s rz iz
  exact ⟨x,y,ix,iy,pair⟩

theorem bs_half_iff (s : Start Q e f o) :
    bs_half Q e f t ↔ ∃ z a, UnitInterior Q z ∧ Plus Q e f z a e ∧ Times Q e f a t e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · intro half
    have nt := bs_half_live s half
    obtain ⟨u,b,ad,tr,lt⟩ := half
    obtain ⟨a,ra,_,ta,_⟩ := p.two_sided_inverse ad.radial nt
    obtain ⟨z,az⟩ := g.solve p.origin ra (adjoint_unit p).1
    have za := g.commute p.origin az
    have inv := cx_ab s ta
    exact ⟨z,a,(bs_trace_line s za inv ad tr).mpr lt,za,inv⟩
  rintro ⟨z,a,iz,za,inv⟩
  have rt := (product_axes inv).2
  obtain ⟨u,ad⟩ := adjoint_exists p rt
  obtain ⟨b,tr⟩ := g.sum_exists p.origin rt ad.1
  exact ⟨u,b,ad,tr,(bs_trace_line s za inv ad tr).mp iz⟩

theorem bs_forward (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (d : X) (hit : bs_open Q L d) : ∃ t, bs_half Q e f t ∧ Cube Q e t d := by
  obtain ⟨x,y,ix,iy,cell⟩ := hit
  obtain ⟨z,a,t,iz,za,inv,td⟩ := bs_read s (fun _ => bs_cauchy_inner s ix iy) ((l _ _ _).mp cell)
  exact ⟨t,(bs_half_iff s).mpr ⟨z,a,iz,za,inv⟩,td⟩

theorem bs_backward (h : rf_law Q e o) (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (half : bs_half Q e f t) (td : Cube Q e t d) : bs_axis Q e L d := by
  obtain ⟨z,a,iz,za,inv⟩ := (bs_half_iff s).mp half
  have rz := ((s.1.spine.incidence.projective_plus s.1.spine.moves _ _ _).mpr za).1
  obtain ⟨x,y,rx,ry,ix,iy,pair⟩ := bs_factor h s rz iz
  exact ⟨x,y,rx,ry,ix,iy,(l _ _ _).mpr (bs_cell s pair za inv td)⟩

theorem bs_weaken (a : bs_axis Q e L d) : bs_open Q L d := by
  obtain ⟨x,y,_,_,ix,iy,cell⟩ := a
  exact ⟨x,y,ix,iy,cell⟩

/-- Both entries can be taken on one axis, strictly inside the unit ball. -/
theorem bs_range (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) (d : X) :
    (bs_open Q L d ↔ bs_axis Q e L d) ∧
    (bs_open Q L d ↔ ∃ t, bs_half Q e f t ∧ Cube Q e t d) := by
  have l := ((rf_seen (rf_forward h).1).mp obs).2
  have back : (∃ t, bs_half Q e f t ∧ Cube Q e t d) → bs_axis Q e L d :=
    fun ⟨_,test,cell⟩ => bs_backward h s l test cell
  exact ⟨⟨fun a => back (bs_forward s l d a),bs_weaken⟩,
    ⟨bs_forward s l d,fun a => bs_weaken (back a)⟩⟩

theorem bs_no_zero (s : Start Q e f o) (l : Agree L (Dual Q e false))
    (hit : bs_open Q L d) : ¬ Origin Q d := by
  obtain ⟨t,half,td⟩ := bs_forward s l d hit
  exact fun zero => bs_half_live s half ((compact_cube_zero s.1.spine td).mp zero)

#print axioms bs_pair_range
#print axioms bs_half_iff
#print axioms bs_forward
#print axioms bs_backward
#print axioms bs_weaken
#print axioms bs_range
#print axioms bs_no_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
