import ReturnGrowDilateOrbit
import ReturnExcGates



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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}
variable {N' : Y → Y → Prop}

/-- Postcompose any incidence correspondence by a target symmetry.
    A single adjustment matches both kernels, operations and readings.
    The transported steps agree by rows everywhere and exactly on the axis. -/
theorem gr_dilate_carry (h : ex_joint Q e o M) (j : ex_joint R E O N')
    (g : Bridge Q R G) :
    ∃ D, Bridge R R D ∧
      let H := fun x t => ∃ y, G x y ∧ D y t
      Bridge Q R H ∧ H e E ∧ H o O ∧ ir_carry_ops H Q R e E ∧
      (∀ sign, ir_carry H (Dual Q e sign) (Dual R E sign) ∧
        ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
        ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign)) ∧
      (∀ x y i k l, H x i → H y k → M x y → N' i l → SameRow R k l) ∧
      (∀ x y i k, H x i → H y k → Radial Q e x → (M x y ↔ N' i k)) := by
  obtain ⟨v,ev⟩ := g.left e
  obtain ⟨D,d,ve⟩ := gr_dilate_align h j g ev
  let H := fun x t => ∃ y, G x y ∧ D y t
  have b : Bridge Q R H := gr_dilate_post g d
  have de : H e E := ⟨v,ev,ve⟩
  obtain ⟨u,ou⟩ := b.left o
  have eq := (((ex_projections j).2.1 u).1).mp ((b.origin ou).mp (ex_projections h).1)
  have p : DistinctAxis Q e := (ir_iff.mp (ex_reconstruct h)).1
  have s : DistinctAxis R E := (ir_iff.mp (ex_reconstruct j)).1
  refine ⟨D,d,b,de,eq ▸ ou,(ex_operations h j b).2.mp de,
    fun sign => ⟨ex_labels h b de s sign,ir_carry_quadrance p s b de sign,
      ir_carry_spread p s b de sign⟩,?_,?_⟩
  · intro x y i k l xi yk xy il
    exact (ex_compare h j b xi yk xy il).1.mpr de
  intro x y i k xi yk rx
  have ri := ir_carry_push_radial s b de xi rx
  exact (ex_successor h rx).trans ((ir_carry_plus p s b de de xi yk).trans
    (ex_successor j ri).symm)

/-- Within each class of incidence relations connected by a bridge,
    both signed kernels together are unique up to correspondence. -/
theorem gr_dilate_unique (h : ex_joint Q e o M) (j : ex_joint R E O N') :
    (∃ G, Bridge Q R G) ↔
    ∃ G, Bridge Q R G ∧ G e E ∧ G o O ∧ ∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign) := by
  constructor
  · rintro ⟨G,g⟩
    obtain ⟨D,_,b,de,dz,_,carry,_⟩ := gr_dilate_carry h j g
    exact ⟨_,b,de,dz,fun sign => (carry sign).1⟩
  rintro ⟨G,g,_⟩
  exact ⟨G,g⟩

#print axioms gr_dilate_carry
#print axioms gr_dilate_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
