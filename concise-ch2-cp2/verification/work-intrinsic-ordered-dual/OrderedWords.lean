import OrderedLinear

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

/-- The ordered identities follow for arbitrary directions. -/
theorem ordered_words (r : ReturnsAt K e f o) {a : Rc}
    (phase : ordered_phase r.spine a) {d : Rc × Rc → Rc × Rc}
    (scaled : ∀ v, ordered_eq2 (d v) (ordered_scale r.spine a v)) :
    ordered_products r.spine d := by
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  have rot := fun v => ordered_rotate r phase.1 (scaled v)
  have shift (v w x) := T.trans (rot v (ordered_boost p w x))
    (T.symm (T.trans (ordered_B_congr p v (rot w x)) (ordered_commute r a v _)))
  refine ⟨shift,?_⟩
  intro v w x
  let z := ordered_boost p v (ordered_boost p w x)
  have swap := T.trans (ordered_B_congr p v (rot w x)) (ordered_commute r a v _)
  exact T.trans (rot v (ordered_compact p (d w) x))
    (T.trans (ordered_act_congr p (R.refl a) swap)
      (T.trans (ordered_twice r a a z) (ordered_act_congr p phase.2 (T.refl z))))

#print axioms ordered_words
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
