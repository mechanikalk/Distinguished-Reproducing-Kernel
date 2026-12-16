import ReturnDirectionSwap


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

/-- The exchange takes unit to second mark and second mark to multiplier.
    These marks determine distinct live directions. -/
theorem dr_swap_axes (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    ¬ Origin (Links K) e ∧ ¬ Origin (Links K) f ∧ ¬ Radial (Links K) e f ∧
    dr_swap (Links K) e f a e f ∧ dr_swap (Links K) e f a f a := by
  have p := r.spine
  have gf := p.incidence.mark p.origin
  exact ⟨p.unit,p.upright,fun rf => p.upright ((p.silent rf p.high).symm ▸ p.origin),
    ⟨_,_,_,p.row_zero (.inl rfl),p.times_zero_right ra,gf⟩,
    ⟨_,_,_,gf,p.unit_right ra,p.row_zero ra⟩⟩

/-- Two applications give precisely the recovered dilation, including any
    alternate names with the same incidence row. -/
theorem dr_swap_twice (r : ReturnsAt K e f o) :
    (∃ y, dr_swap (Links K) e f a x y ∧ dr_swap (Links K) e f a y z) ↔
    ProjectiveScale (Links K) e a x z := by
  have p := r.spine
  constructor
  · rintro ⟨y,⟨_,_,_,gx,av,gy⟩,⟨_,_,_,gy',au,gz⟩⟩
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gy' (fun _ => Iff.rfl)
    exact (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨(product_axes av).1,_,_,_,_,gx,au,av,gz⟩
  · intro sc
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,au,av,gz⟩ := scaled_axes p gx sc
    obtain ⟨y,gy⟩ := p.incidence.make p.moves (product_axis av) gx.1
    exact ⟨y,⟨_,_,_,gx,av,gy⟩,⟨_,_,_,gy,au,gz⟩⟩

/-- Every direction has a representative returned to that direction
    by two consecutive exchanges. -/
theorem dr_swap_returns (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) (x : X) :
    ∃ y z, dr_swap (Links K) e f a x y ∧ dr_swap (Links K) e f a y z ∧
      Radial (Links K) x z := by
  have p := r.spine
  obtain ⟨D,d,de⟩ := p.moves.dilations a ra
  obtain ⟨z,dz⟩ := d.total x
  have sc : ProjectiveScale (Links K) e a x z := ⟨ra,D,z,d,de,dz,fun _ => Iff.rfl⟩
  obtain ⟨y,xy,yz⟩ := (dr_swap_twice r).mpr sc
  exact ⟨y,z,xy,yz,d.ray dz⟩

/-- A root k constructs a live fixed direction with coordinates (k,1).
    Choosing the actual dilation image avoids any row separation premise. -/
theorem dr_swap_iff (r : ReturnsAt K e f o) :
    dr_ray (Links K) (dr_swap (Links K) e f a) ↔ ∃ k, Times (Links K) e f k k a := by
  have p := r.spine
  constructor
  · rintro ⟨_,_,nx,xy,ray⟩
    exact dr_swap_root r nx xy ray
  rintro ⟨k,kk⟩
  have rk := (product_axes kk).1
  obtain ⟨x,gx⟩ := p.incidence.make p.moves rk (.inl rfl)
  obtain ⟨D,d,de⟩ := p.moves.dilations k rk
  obtain ⟨y,dy⟩ := d.total x
  have sc : ProjectiveScale (Links K) e k x y := ⟨rk,D,y,d,de,dy,fun _ => Iff.rfl⟩
  obtain ⟨_,_,kk',ke,gy⟩ := scaled_axes p gx sc
  obtain rfl := p.incidence.rays.single kk' kk
  obtain rfl := p.incidence.rays.single ke (p.unit_right rk)
  refine ⟨x,y,?_,⟨_,_,_,gx,p.unit_right (product_axis kk),gy⟩,d.ray dy⟩
  intro ho
  obtain rfl := p.pin ho
  have eq := (p.incidence.coords p.moves gx (p.row_zero (zero_axis p.origin))
    (fun _ => Iff.rfl)).2
  exact p.unit (eq.symm ▸ p.origin)

theorem dr_swap_aligned_root (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (xy : dr_swap (Links K) e f a x y) (ray : Aligned (Links K) x y) :
    ∃ k, Times (Links K) e f k k a := by
  obtain ⟨t,rt,ty⟩ := ray
  obtain ⟨i,j,w,gx,aj,_,_,wy,d,l,cd,rd,il,yl⟩ := xy
  exact dr_swap_root r nx ⟨i,j,w,gx,aj,product_axis aj,gx.1,
    fun u ru => (wy u ru).trans (ty u).symm,d,l,cd,rd,il,
    fun v rv => (ty v).trans (yl v rv)⟩ rt

#print axioms dr_swap_axes
#print axioms dr_swap_twice
#print axioms dr_swap_returns
#print axioms dr_swap_iff
#print axioms dr_swap_aligned_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
