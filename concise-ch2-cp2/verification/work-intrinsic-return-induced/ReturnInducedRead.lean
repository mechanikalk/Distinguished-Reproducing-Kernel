import ReturnInducedLeast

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

def idc_in (V : Y → Prop) (x : Subtype V) (y : Y) := x.val=y

theorem idc_descend {A : Subtype V → Subtype V → Subtype V → Prop}
    (onto : ∀ u, ∃ x, idc_trace T V x u)
    (a : ir_carry (idc_trace T V) K A) (b : ir_carry T K C) :
    ir_carry (idc_in V) A C := by
  rintro u v w i j k rfl rfl rfl
  obtain ⟨x,xu⟩ := onto u
  obtain ⟨y,yv⟩ := onto v
  obtain ⟨z,zw⟩ := onto w
  exact (a xu yv zw).symm.trans (b xu yv zw)

theorem idc_algebra {e' : Subtype V}
    (onto : ∀ u, ∃ x, idc_trace T V x u)
    (a : ir_carry_ops (idc_trace T V) Q (idc_rel R V) e e') (b : ir_carry_ops T Q R e E) :
    ir_carry_ops (idc_in V) (idc_rel R V) R e' E := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := a
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇⟩ := b
  refine ⟨idc_descend onto @a₁ @b₁,idc_descend onto @a₂ @b₂,
    idc_descend onto @a₃ @b₃,idc_descend onto @a₄ @b₄,
    idc_descend onto @a₅ @b₅,idc_descend onto @a₆ @b₆,?_⟩
  rintro u v i j rfl rfl
  obtain ⟨x,xu⟩ := onto u
  obtain ⟨y,yv⟩ := onto v
  exact (a₇ xu yv).symm.trans (b₇ xu yv)

theorem idc_read (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : Subtype V) (ee : gp_grid Q e f R E F T e i.val)
    (d : Bridge Q (idc_rel R V) (idc_trace (gp_grid Q e f R E F T) V))
    (a : DistinctAxis (idc_rel R V) i) :
    ir_carry_ops (idc_in V) (idc_rel R V) R i E ∧
    ∀ sign,
      ir_carry (idc_in V) (Projective.quadrance (idc_rel R V) i sign) (Projective.quadrance R E sign) ∧
      ir_carry (idc_in V) (Projective.spread (idc_rel R V) i sign) (Projective.spread R E sign) := by
  have p : DistinctAxis Q e := s.1.axis
  have w : idc_trace (gp_grid Q e f R E F T) V e i := ee
  exact ⟨idc_algebra d.right (ir_carry_operations p a d w) (gp_logic s t m),
    fun sign => ⟨idc_descend d.right (ir_carry_quadrance p a d w sign) (gp_quadrance s t m sign),
      idc_descend d.right (ir_carry_spread p a d w sign) (gp_spread s t m sign)⟩⟩

#print axioms idc_in
#print axioms idc_descend
#print axioms idc_algebra
#print axioms idc_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
