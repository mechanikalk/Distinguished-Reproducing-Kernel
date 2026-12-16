import ReturnMacBase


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- The reciprocal of a cube is again a cube. The inverse convention
    sends zero to zero, so this includes the pole of the reciprocal form. -/
theorem mc_range_reciprocal (s : Start Q e f o) (cell : Dual Q e false x y d) :
    ∃ b a, Times Q e f b b a ∧ Times Q e f a b d := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have mul := p.incidence.projective_times p.moves
  obtain ⟨u,_,read⟩ := cell
  change ∃ t, Cube Q e u t ∧ ((Origin Q t ∧ Origin Q d) ∨ Projective.inverse Q e t d) at read
  obtain ⟨_,cube,inv⟩ := read
  obtain ⟨b,z,_,bz,other⟩ := nx_invert p ab cube
  have eq := nx_reciprocal p (nx_swap_inverse p ab other) (nx_swap_inverse p ab inv)
  obtain rfl := eq
  obtain ⟨a,bb,ab'⟩ := bz
  exact ⟨b,a,(mul _ _ _).mp bb,(mul _ _ _).mp ab'⟩

/-- Every scalar cube is already present in the radial part of each
    unit column. The reciprocal column uses one minus the inverse
    argument, with the same construction at zero. -/
theorem mc_range_columns (s : Start Q e f o) (d : X) :
    ((∃ x, Radial Q e x ∧ Dual Q e true x e d) ↔
      ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x, Radial Q e x ∧ Dual Q e false x e d) ↔
      ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  have g := Seed.moves p.incidence p.moves
  refine ⟨cb_column p d,fun ⟨_,_,cell⟩ => mc_range_reciprocal s cell,?_⟩
  rintro ⟨x,a,xx,ax⟩
  have cube : Cube Q e x d := ⟨a,(mul _ _ _).mpr xx,(mul _ _ _).mpr ax⟩
  obtain ⟨u,v,ru,uv,inv⟩ := nx_invert p (cx_ab s) cube
  obtain ⟨b,ub⟩ := g.solve p.origin ru (adjoint_unit p).1
  have minus := (p.incidence.projective_plus p.moves _ _ _).mpr (g.commute p.origin ub)
  exact ⟨b,minus.1,u,⟨b,p.unit_pair minus.1,minus⟩,v,uv,nx_swap_inverse p (cx_ab s) inv⟩

/-- Over the full algebraic plane both ranges are precisely the
    scalar cubes. No restriction to a metric domain is imposed. -/
theorem mc_ranges (s : Start Q e f o) (d : X) :
    ((∃ x y, Dual Q e true x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x y, Dual Q e false x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) := by
  refine ⟨cb_range s.1.spine d,fun ⟨_,_,cell⟩ => mc_range_reciprocal s cell,?_⟩
  intro cube
  obtain ⟨x,_,cell⟩ := (mc_range_columns s d).2.mpr cube
  exact ⟨x,e,cell⟩

#print axioms mc_range_reciprocal
#print axioms mc_range_columns
#print axioms mc_ranges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
