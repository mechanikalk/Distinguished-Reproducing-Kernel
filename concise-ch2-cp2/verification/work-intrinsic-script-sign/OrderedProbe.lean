import OrderedMark
import OrderedCongr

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

/-- Use one input z on the first spatial axis. Read the two spatial
    components of the mixed word and just one component of the square. -/
def ordered_probe (p : Spine Q e f o) (u : Sc × Sc) :=
  let E := polar_code_one Q e
  let Z := polar_code_zero p
  let U := (E,Z)
  let z := (Z,U)
  let B := ordered_boost p U
  let C := ordered_compact p u
  let M := ordered_act p (polar_code_neg p E)
  ordered_eq2 (C (B z)).2 (B (C z)).2 ∧ eqc (C (C z)).2.1 (M (B (B z))).2.1

/-- A successful test determines the candidate's axis, conjugate and
    square. There is no direction map on the input side. -/
theorem ordered_pin (r : ReturnsAt K e f o) {u : Rc × Rc} (test : ordered_probe r.spine u) :
    ordered_phase r.spine u.1 ∧
      ordered_eq2 u (ordered_scale r.spine u.1 (polar_code_one (Links K) e,polar_code_zero r.spine)) := by
  let p := r.spine
  let E := polar_code_one (Links K) e
  let Z := polar_code_zero p
  let U := (E,Z)
  let m := polar_code_neg p E
  let a := polar_code_neg p (ordered_h p U u)
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,_,_,mul1,_⟩ := polar_code_laws r
  obtain ⟨unit,first⟩ := ordered_mark r
  have scaled : ordered_eq2 u (ordered_scale p a U) :=
    P.trans (P.symm (ordered_one r unit u)) test.1
  have val : eqc u.1 a := R.trans scaled.1 (mul1 a)
  have flipped := R.trans val (polar_code_opposite p (first u))
  have sk := R.trans (R.symm (polar_code_neg_neg r (polar_code_star p u.1)))
    (R.symm (polar_code_opposite p flipped))
  have scaledU := ordered_one r unit U
  have square : eqc (polar_code_mul p a u.1) m :=
    R.trans test.2 (R.trans (polar_code_prod p (R.refl m) scaledU.1) (mul1 m))
  exact ⟨⟨sk,R.trans (polar_code_prod p val (R.refl u.1)) square⟩,
    P.trans scaled (ordered_scale_congr p (R.symm val) (P.refl U))⟩

#print axioms ordered_probe
#print axioms ordered_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
