import TrackReturn
import TrackMarks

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The same comparison of stages works at the original thermal
    exponents and gives the strict exponent criterion at all scales. -/
theorem trq_heat (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L)
    (r : ReturnsAt K e g o) (ee : IntrinsicSum (Links K) e e d) :
    (rg_decays K e g 3 2 ↔ trq_fine (Links K) e o d) ∧
    (rg_decays K e g 3 2 ↔ trq_close (Links K) e o d K L) ∧
    (∀ a b : Nat, 1 ≤ b → (rg_decays K e g a b ↔ trq_close (Links K) e o d K L ∧ b < a)) ∧
    ((∃ s, trq_approach (Links K) e o d s) ↔ rg_decays K e g 3 2 ∧ ∃ x, K x e d) := by
  have m := trm_decay_iff w r
  have c := trq_close_marks w read ee
  have p := trq_columns w read ee
  exact ⟨m.trans (trq_fine_iff w ee).symm,m.trans c.symm,
    fun _ _ h => (trm_decay w r h).trans (and_congr c.symm Iff.rfl),
    p.2.1.trans (and_congr m.symm p.2.2.symm)⟩

theorem trq_output_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (h : tr_marks Q e o) :
    (tx_root Q e o ↔ ∃ x, K x e d) ∧
    (tx_root Q e o ↔ ∃ x, L x e d) ∧
    (tx_root Q e o ↔ ∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ∧
    (tx_root Q e o ↔ ∃ s, trq_approach Q e o d s) := by
  have q := (cq_column w read (trq_two w ee)).2.2
  have k := (cq_double w ee).trans q.1.symm
  have l := (cq_double w ee).trans q.2.symm
  have p := trq_columns w read ee
  exact ⟨k,l,k.trans (Iff.trans ⟨fun u => ⟨trq_no_cap w h,u⟩,And.right⟩ p.1.symm),
    l.trans (Iff.trans ⟨fun u => ⟨h,u⟩,And.right⟩ p.2.1.symm)⟩

#print axioms trq_heat
#print axioms trq_output_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
