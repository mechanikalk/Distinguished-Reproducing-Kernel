import ReturnCorPlaneOrientations
import ReturnCorDatum
import ReturnIntersectionOriginal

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- One comparison of the generated axes, with its induced relation on
    the point grids and exact transport of both signed output tables. -/
def cor_dual (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (T : X → Y → Prop) :=
  let U := idc_core Q e f o
  let V := idc_core R E F O
  let G := fun (x : Subtype U) (y : Subtype V) => gp_grid Q e f R E F T x.val y.val
  cor_plane_axes Q e f o R E F O T ∧ Bridge (idc_rel Q U) (idc_rel R V) G ∧
    G ⟨e,idc_unit Q e f o⟩ ⟨E,idc_unit R E F O⟩ ∧
    ∀ sign, ir_carry G (idc_table (Dual Q e sign) U) (idc_table (Dual R E sign) V)

theorem cor_dual_iff (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    cor_dual Q e f o R E F O T ↔ cor_plane_axes Q e f o R E F O T := by
  refine ⟨fun a => a.1,?_⟩
  intro a
  obtain ⟨_,_,eu,_,d⟩ := cor_axes_graph h s k t a
  have pair := tn_across (ix_solution h s) (ix_solution k t) d
  refine ⟨a,d,eu,?_⟩
  intro sign
  cases sign with
  | true => exact pair.1.mpr eu
  | false => exact pair.2.mpr eu

/-- Every two marked return planes have two such comparisons. These
    coincide on the generated fixed line and separate on a skew unit. -/
theorem cor_exact (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    ∃ A B, cor_dual Q e f o R E F O A ∧ cor_dual Q e f o R E F O B ∧
      (∀ {x y}, cor_graph Q e f o R E F O x y → A x y ∧ B x y) ∧
      (∃ i I J, AxialPhase Q e f o i ∧ AxialPhase R E F O I ∧ AxialPhase R E F O J ∧
        I ≠ J ∧ Plus R E F I J O ∧ A i I ∧ B i J ∧
        gp_grid Q e f R E F A i I ∧ gp_grid Q e f R E F B i J ∧ ¬ gp_grid Q e f R E F B i I) ∧
      ∀ W, cor_plane_axes Q e f o R E F O W →
        (∀ x y, W x y ↔ A x y) ∨ (∀ x y, W x y ↔ B x y) := by
  obtain ⟨a,b,pa,pb,inc,sep,all⟩ := cor_axes_two h s k t (cor_match (cor_full h s) s (cor_full k t) t)
  exact ⟨a,b,(cor_dual_iff h s k t).mpr pa,(cor_dual_iff h s k t).mpr pb,@inc,sep,all⟩

#print axioms cor_dual
#print axioms cor_dual_iff
#print axioms cor_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
