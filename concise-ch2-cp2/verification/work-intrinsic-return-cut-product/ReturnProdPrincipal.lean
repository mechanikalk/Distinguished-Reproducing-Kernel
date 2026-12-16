import ReturnProdCancel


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

variable {V W Z : X → Prop}

/-- If the first factor has a point value, it is positive because the
    product reaches one. Its scalar inverse gives a principal solution,
    and cancellation identifies that solution with the second cut. -/
theorem pm_inv_principal (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x)
    (real : mc_real Q e f U) : mc_real Q e f V := by
  have p := s.1.spine
  have live := pm_witness s u v ((i e).mpr (norm_refl p (adjoint_unit p).1))
  obtain ⟨x,fx,rep⟩ := real
  obtain ⟨a,ua,oa⟩ := id live
  have ox := norm_strict_left p s.from_contact oa ((rep a).mp ua)
  obtain ⟨y,_,_,xy,_,_⟩ := p.two_sided_inverse fx.1 (lub_live s ox)
  have oy := lub_le s (lub_pos_inv s ox xy)
  have w := mc_pos_point s oy
  have j (z : X) : pm_mul Q e f o U (mc_point Q e f y) z ↔ mc_point Q e f e z :=
    (pm_congr rep (fun _ => Iff.rfl) z).trans (pm_point s (lub_le s ox) oy xy)
  exact ⟨y,mc_right s (adjoint_zero p) oy,pm_unique h s bd u v w i j⟩

theorem pm_inv_real (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (i : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) :
    mc_real Q e f U ↔ mc_real Q e f V :=
  ⟨pm_inv_principal h s bd u v i,
    pm_inv_principal h s bd v u (fun x => (pm_comm s).trans (i x))⟩

#print axioms pm_inv_principal
#print axioms pm_inv_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
