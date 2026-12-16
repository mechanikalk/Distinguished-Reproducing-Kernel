import ReturnContactOmission
import ReturnContactStill
import ReturnReadingFrame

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

/-- Local separation at e and the radial tests suffice for the empty row. -/
theorem cpx_empty (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y) : Origin Q o := by
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  have no := cpx_partial sym step loc q d fe proj
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have free : ¬ M e e := by
    intro ee
    have row := dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
    exact ne (((ax e (.inl rfl)).resolve_left ne).2 o row).symm
  intro z oz
  exact rg_mobile sym step q d fe axis fixed
    (fun v => cpx_immobile sym step free loc q d fe ax proj miss v z oz) z oz

/-- Joint silence has been turned into actual emptiness. -/
theorem cpx_visible (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o) (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have z := cpx_empty sym step loc q d fe ax proj
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  have row := cpx_quiet sym step q nf proj ex fx
    (show sx_quiet Q e o from fun t _ => z t) (fun t _ => z t)
  exact fun t xt => z t ((row t).mp xt)

#print axioms cpx_empty
#print axioms cpx_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
