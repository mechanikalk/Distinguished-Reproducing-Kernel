import ReturnParallelArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- One translation determines addition on the scalar axis, even before
commutativity. Divide b by a on the left and multiply 1+t on the left by a. -/
theorem zph_shift (p : Spine Q e f o) (rb : Radial Q e b) :
    Plus Q e f a b z ↔ (a=o ∧ b=z) ∨
      ∃ t u, Times Q e f a t b ∧ Plus Q e f e t u ∧ Times Q e f a u z := by
  have ops := Seed.moves p.incidence p.moves
  have zero := ops.commute p.origin (ops.plus_zero rb p.origin)
  constructor
  · intro h
    have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr h).1
    rcases p.split ra with silent|live
    · obtain rfl := p.pin silent
      exact .inl ⟨rfl,ops.single p.origin zero h⟩
    obtain ⟨t,rt,atb,_⟩ := p.divide_left ra live rb
    obtain ⟨u,etu⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) rt
    obtain ⟨_,au⟩ := p.product ra etu.1
    have add := p.left_dist etu (p.unit_right ra) atb au
    exact .inr ⟨t,u,atb,etu,ops.single p.origin add h ▸ au⟩
  rintro (⟨rfl,rfl⟩|⟨_,_,atb,etu,au⟩)
  · exact zero
  exact p.left_dist etu (p.unit_right (product_axes atb).1) atb au

/-- The one translation is the intrinsic sum restricted to the axis. -/
theorem zph_step (p : Spine Q e f o) (rt : Radial Q e t) (ru : Radial Q e u) :
    Plus Q e f e t u ↔ IntrinsicSum Q e t u := by
  have link := p.incidence.projective_plus p.moves e t u
  exact ⟨fun h => (link.mpr h).2.2.2,fun h => link.mp ⟨.inl rfl,rt,ru,h⟩⟩

/-- In the translated branch, axis membership follows from the
multiplications, so no extra restriction on the witnesses is required. -/
theorem zph_intrinsic_shift (p : Spine Q e f o) (rb : Radial Q e b) :
    Plus Q e f a b z ↔ (a=o ∧ b=z) ∨
      ∃ t u, Times Q e f a t b ∧ IntrinsicSum Q e t u ∧ Times Q e f a u z := by
  apply (zph_shift p rb).trans
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,u,g,h,k⟩
    exact ⟨t,u,g,(zph_step p (product_axes g).2 (product_axes k).2).mp h,k⟩
  rintro ⟨t,u,g,h,k⟩
  exact ⟨t,u,g,(zph_step p (product_axes g).2 (product_axes k).2).mpr h,k⟩

#print axioms zph_shift
#print axioms zph_step
#print axioms zph_intrinsic_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

