import ReturnBallRange
import ReturnBallBranches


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

/-- Strict order of nonnegative scalars is detected by their cubes. -/
theorem bs_pos_order (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (oy : NormBelow Q e f o y)
    (xb : Cube Q e x b) (yv : Cube Q e y v) :
    NormLess Q e b v ↔ NormLess Q e x y := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,xsq,xcu⟩ := xb
  obtain ⟨u,ysq,ycu⟩ := yv
  have xx := (mul _ _ _).mp xsq
  have ax := (mul _ _ _).mp xcu
  have yy := (mul _ _ _).mp ysq
  have uy := (mul _ _ _).mp ycu
  have le := mc_root_order h s ox oy xx ax yy uy
  have ge := mc_root_order h s oy ox yy uy xx ax
  constructor
  · intro lt
    apply lub_lt s (le.mp (lub_le s lt))
    intro eq
    subst y
    exact lub_absurd s lt (ge.mpr (norm_refl p (product_axes xx).1))
  intro lt
  apply lub_lt s (le.mpr (lub_le s lt))
  intro eq
  subst v
  exact lub_absurd s lt (ge.mp (norm_refl p (product_axis ax)))

theorem bs_pos_half (h : rf_law Q e o) (s : Start Q e f o)
    (oy : NormBelow Q e f o y) (ot : NormBelow Q e f o t) (half : Plus Q e f y y e) :
    bs_half Q e f t ↔ NormLess Q e y t := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fy := mc_right s (adjoint_zero p) oy
  have ft := mc_right s (adjoint_zero p) ot
  constructor
  · rintro ⟨u,b,ad,tr,eb⟩
    have eq := adjoint_unique p ad ft
    subst u
    rcases lub_cases h s fy ft with yt|ty
    · exact yt
    exact False.elim (lub_absurd s eb (positive_below_add p s.from_contact ty ty tr half))
  intro yt
  obtain ⟨b,tt⟩ := g.sum_exists p.origin ft.1 ft.1
  exact ⟨t,b,ft,tt,(lim_plus s fy ft half tt (lub_le s yt)).2 yt⟩

/-- A half-plane root of a nonnegative output cannot lie on the
    branch where the negative of that output is a cube above one. -/
theorem bs_pos_real (h : rf_law Q e o) (s : Start Q e f o)
    (od : NormBelow Q e f o d) (td : Cube Q e t d) (half : bs_half Q e f t) :
    NormBelow Q e f o t := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  rcases bs_real_branches h s td (mc_right s (adjoint_zero p) od) half with
    ⟨_,ot⟩|⟨b,w,eb,⟨a,sq,cu⟩,dw⟩
  · exact lub_le s ot
  have ob := norm_strict_right p s.from_contact (lub_le s (lub_unit_positive s)) eb
  have aw := (mul _ _ _).mp cu
  have wo := (norm_add_iff p (g.plus_zero (product_axis aw) p.origin)
    (g.commute p.origin dw)).mpr od
  have ro := (adjoint_zero p).1
  have oo := p.times_zero_right ro
  have le := mc_root_order h s (lub_le s ob) (norm_refl p ro) ((mul _ _ _).mp sq) aw oo oo
  exact False.elim (lub_absurd s ob (le.mp wo))

/-- The midpoint from the origin to the unit supplies the endpoint
    of the nonnegative cubic range. -/
theorem bs_eighth (s : Start Q e f o) :
    ∃ y z, NormBelow Q e f o y ∧ Plus Q e f y y e ∧ Cube Q e y z := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨y,⟨d,od,yd⟩,fy,oy,_,_⟩ :=
    dy_middle s (adjoint_zero p) (adjoint_unit p) (lub_unit_positive s)
  have eq := g.cancel p.origin ((add _ _ _).mp od) (g.commute p.origin (g.plus_zero fy.1 p.origin))
  subst d
  obtain ⟨z,yz⟩ := bs_cube p fy.1
  exact ⟨y,z,lub_le s oy,(add _ _ _).mp yd,yz⟩

/-- Among nonnegative outputs, the open ball realizes precisely the cubes
    strictly above the cube of the half-unit. -/
theorem bs_positive (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (od : NormBelow Q e f o d) (oy : NormBelow Q e f o y) (half : Plus Q e f y y e)
    (edge : Cube Q e y z) :
    bs_open Q L d ↔ NormLess Q e z d ∧ (∃ t, Cube Q e t d) := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  refine Iff.trans (bs_range h s obs d).2 ?_
  constructor
  · rintro ⟨t,test,td⟩
    have ot := bs_pos_real h s od td test
    exact ⟨(bs_pos_order h s oy ot edge td).mpr ((bs_pos_half h s oy ot half).mp test),t,td⟩
  rintro ⟨zd,t,u,sq,cu⟩
  obtain ⟨x,a,ox,xx,ax⟩ :=
    mc_abs_cube h s (lub_cone s od) ((mul _ _ _).mp sq) ((mul _ _ _).mp cu)
  have xd : Cube Q e x d := ⟨a,(mul _ _ _).mpr xx,(mul _ _ _).mpr ax⟩
  exact ⟨x,(bs_pos_half h s oy ox half).mpr ((bs_pos_order h s oy ox edge xd).mp zd),xd⟩

#print axioms bs_pos_order
#print axioms bs_pos_half
#print axioms bs_pos_real
#print axioms bs_eighth
#print axioms bs_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
