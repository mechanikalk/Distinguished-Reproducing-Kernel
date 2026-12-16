import ReturnProdPair
import ReturnProdSelection
import ReturnProdGap
import ReturnProdApart
import ReturnProdSquare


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

/-- Each table can record the local test, the inversion criterion,
    and the scope of the two diagonal evaluations. -/
theorem pm_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (pm_local K e ↔ rv_closed K) ∧
      (pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        (∀ U, mc_pos R E F O U →
          ∃ V, mc_pos R E F O V ∧ ∀ y, pm_mul R E F O V V y ↔ U y) ∧
        (hr_bounded R E F →
          (∀ U, mc_pos R E F O U → (pm_live R E O U ↔
            ∃ V, mc_pos R E F O V ∧ ∀ y, pm_mul R E F O U V y ↔ mc_point R E F E y)) ∧
          (∀ V, (∃ U W A B, pm_channels R E F O V U W A B) ↔ mc_pos R E F O V ∧ V E) ∧
          (∀ A, (∃ V U W B, pm_channels R E F O V U W A B) ↔ mc_pos R E F O A) ∧
          (∀ B, (∃ V U W A, pm_channels R E F O V U W A B) ↔
            mc_pos R E F O B ∧ ∃ y, lub_upper R E F B y ∧ NormLess R E y E))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  refine ⟨pm_local_closed h,pm_local_iff h,?_,fold⟩
  intro Y R E F O frame
  have law := frame.1
  have s := frame.2.1
  constructor
  · intro U u
    obtain ⟨V,v,p,_⟩ := pm_sqrt law s u
    exact ⟨V,v,p⟩
  intro bd
  refine ⟨?_,fun _ => pm_range law s bd,fun _ => pm_compact law s bd,fun _ => pm_boundary law s bd⟩
  intro U u
  constructor
  · intro live
    obtain ⟨V,v,_,p⟩ := pm_inverse law s bd u live
    exact ⟨V,v,p⟩
  rintro ⟨V,v,p⟩
  exact pm_witness s u v ((p E).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

#print axioms pm_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
