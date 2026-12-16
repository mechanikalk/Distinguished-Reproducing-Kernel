import ReturnIntersectionOutput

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

theorem ix_origin (s : Start Q e f o) : idc_core Q e f o o := by
  have p := s.1.spine
  have v := idc_closed Q e f o
  obtain ⟨_,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  exact v.2.1 v.1 (v.2.2.1 v.1 neg) neg

theorem ix_upright (s : Start Q e f o) : idc_core Q e f o f :=
  (idc_closed Q e f o).2.2.2.2.2.2 (ix_origin s) (idc_unit Q e f o)
    (s.1.spine.incidence.mark s.1.spine.origin)

theorem ix_scale (s : Start Q e f o) (u : idc_core Q e f o a)
    (v : idc_core Q e f o x) (r : ProjectiveScale Q e a x y) : idc_core Q e f o y := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨l,t⟩ := ix_coords s v g
  obtain ⟨_,_,m,n,k⟩ := scaled_axes p g r
  exact cl.2.2.2.2.2.2 (cl.2.2.2.1 u l m) (cl.2.2.2.1 u t n) k

theorem ix_normal (s : Start Q e f o) (u : Projective.pairing Q e x x e) : Normal Q x := by
  have p := s.1.spine
  obtain ⟨y,n⟩ := (negate_bridge p).right x
  obtain ⟨a,ra,v,_⟩ := pair_value p y x
  have l := Seed.moves p.incidence p.moves
  obtain ⟨_,t⟩ := l.sum_exists p.origin ra u.1
  have eq := pair_unique p (add_first p n v u t) (origin_pair p x)
  exact ⟨_,_,p.origin,n,(pair_hit p v).mpr ((gp_grid_contact s ra).mpr
    (l.commute p.origin (eq ▸ t)))⟩

/-- Normalize a generated nonzero point using a root of its own
    diagonal reading. The inverse used below is the genuine inverse. -/
theorem ix_unit_vector (h : rf_law Q e o) (s : Start Q e f o)
    (u : idc_core Q e f o x) (nx : ¬ Origin Q x) :
    ∃ y t, idc_core Q e f o y ∧ Projective.pairing Q e y y e ∧
      ProjectiveScale Q e t x y ∧ ¬ Origin Q t := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,ra,xx,_⟩ := pair_value p x x
  have na : ¬ Origin Q a := fun w => nx (diagonal_null p (p.pin w ▸ xx))
  obtain ⟨r,sr,rr⟩ := ge_root h s (diagonal_square p s.from_contact xx)
  have ar := norm_square_fixed p sr
  have nr := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr rr) na).1
  obtain ⟨t,rt,nt,inv,rev,_⟩ := p.two_sided_inverse ar.1 nr
  obtain ⟨y,w⟩ := scale_full p rt x
  have ty := cl.2.2.2.2.1 (cl.2.2.2.2.2.1 (ix_pair s u u xx) rr) inv
  have yx := scale_pairing_left p w xx (p.inverse_undo rev rr)
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  have eq := adjoint_unique p (pair_hermitian p yx xy) ar
  exact ⟨y,t,ix_scale s ty u w,scale_pairing_left p w (eq ▸ xy) rev,w,nt⟩

/-- The conjugate quarter-turn is a second generated unit vector. -/
theorem ix_mate (s : Start Q e f o) (u : idc_core Q e f o x)
    (xx : Projective.pairing Q e x x e) :
    ∃ y, idc_core Q e f o y ∧ Projective.pairing Q e y y e ∧ Projective.pairing Q e x y o := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨ua,ub⟩ := ix_coords s u g
  obtain ⟨c,ac⟩ := adjoint_exists p g.1
  obtain ⟨d,bd⟩ := adjoint_exists p g.2.1
  obtain ⟨k,dk⟩ := l.solve p.origin bd.1 (zero_axis p.origin)
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr dk).2.1
  obtain ⟨j,kj⟩ := adjoint_exists p rk
  obtain ⟨_,zero,bj⟩ := (bd.reverse p).negative p kj ⟨_,p.origin,dk⟩
  have neg : Plus Q e f b j o := p.pin zero ▸ bj
  obtain ⟨y,w⟩ := p.incidence.make p.moves rk ac.1
  obtain ⟨_,aa⟩ := p.product g.1 ac.1
  obtain ⟨_,bb⟩ := p.product g.2.1 bd.1
  obtain ⟨_,sum⟩ := l.sum_exists p.origin (product_axis aa) (product_axis bb)
  have eq := pair_unique p (pair_grid p g g ac bd aa bb sum) xx
  have yy := pair_grid p w w kj (ac.reverse p) (cx_negative_mul p dk neg (cx_ab s bb))
    (cx_ab s aa) (l.commute p.origin sum)
  obtain ⟨_,ab⟩ := p.product g.1 g.2.1
  obtain ⟨_,aj⟩ := p.product g.1 kj.1
  exact ⟨y,cl.2.2.2.2.2.2 (cl.2.2.1 (ix_adjoint s ub bd) dk) (ix_adjoint s ua ac) w,
    eq ▸ yy,pair_grid p g w kj (ac.reverse p) aj (cx_ab s ab)
      (l.commute p.origin (p.left_dist neg ab aj (p.times_zero_right g.1)))⟩

#print axioms ix_origin
#print axioms ix_upright
#print axioms ix_scale
#print axioms ix_normal
#print axioms ix_unit_vector
#print axioms ix_mate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
