import ReturnSubplaneBase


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

variable {Z : Type} {P : Z → Z → Prop} {i' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop} {B' : Z → Z → Z → Prop}

/-- Compare the two carriers through a common presentation. -/
def gp_through (G : X → Z → Prop) (H : Y → Z → Prop) (x : X) (y : Y) :=
  ∃ z, G x z ∧ H y z

theorem gp_transfer (a : ir_carry G K B') (b : ir_carry H C B') :
    ir_carry (gp_through G H) K C := by
  rintro _ _ _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩ ⟨_,z,k⟩
  exact (a x y z).trans (b i j k).symm

theorem gp_algebra (a : ir_carry_ops G Q P e i') (b : ir_carry_ops H R P E i') :
    ir_carry_ops (gp_through G H) Q R e E := by
  obtain ⟨a,b₁,c,d,u,v,r⟩ := a
  obtain ⟨a',b',c',d',u',v',r'⟩ := b
  refine ⟨gp_transfer (G:=G) (H:=H) @a @a',gp_transfer (G:=G) (H:=H) @b₁ @b',gp_transfer (G:=G) (H:=H) @c @c',gp_transfer (G:=G) (H:=H) @d @d',
    gp_transfer (G:=G) (H:=H) @u @u',gp_transfer (G:=G) (H:=H) @v @v',?_⟩
  rintro _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩
  exact (r x y).trans (r' i j).symm

theorem gp_cover (a : ∀ x, ∃ z, G x z) (b : ∀ z, ∃ y, H y z) :
    ∀ x, ∃ y, gp_through G H x y := by
  intro x
  obtain ⟨z,xz⟩ := a x
  obtain ⟨y,yz⟩ := b z
  exact ⟨y,z,xz,yz⟩

theorem gp_through_image (a : ∀ y, ∃ z, H y z) (b : ∀ z, ∃ x, G x z) :
    ∀ y, ∃ x, gp_through G H x y := by
  intro y
  obtain ⟨z,yz⟩ := a y
  obtain ⟨x,xz⟩ := b z
  exact ⟨x,z,xz,yz⟩

#print axioms gp_through
#print axioms gp_transfer
#print axioms gp_algebra
#print axioms gp_cover
#print axioms gp_through_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
