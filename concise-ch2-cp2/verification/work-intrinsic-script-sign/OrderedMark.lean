import OrderedBase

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

/-- The two scalar readings used by the marked spatial test. -/
theorem ordered_mark (r : ReturnsAt K e f o) :
    let p := r.spine
    let E := polar_code_one (Links K) e
    let Z := polar_code_zero p
    let U := (E,Z)
    let H := ordered_h p
    eqc (H U U) E ∧ ∀ v, eqc (H U v) (polar_code_star p v.1) := by
  intro p E Z U H
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,add0,_,_,comm,mul1,_⟩ := polar_code_laws r
  have starE : eqc (polar_code_star p E) E :=
    ⟨_,(polar_code_star_read p (polar_code_one_read _ _)).mpr (adjoint_unit p),
      polar_code_one_read _ _⟩
  have h (v : Rc × Rc) : eqc (H U v) (polar_code_star p v.1) := by
    have zero : eqc (polar_code_mul p Z (polar_code_star p v.2)) Z := by
      obtain ⟨_,ry,sy,_⟩ := (polar_code_star p v.2).property
      have z := polar_code_zero_read p
      exact ⟨_,(polar_code_mul_read p z sy).mpr (p.times_zero_left ry),z⟩
    exact R.trans (polar_code_sum p (R.trans (comm E _) (mul1 _)) zero) (add0 _)
  exact ⟨R.trans (h U) starE,h⟩

theorem ordered_one (r : ReturnsAt K e f o) {a : Rc}
    (one : eqc a (polar_code_one (Links K) e)) (v : Rc × Rc) :
    ordered_eq2 (ordered_scale r.spine a v) v := by
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,mul1,_⟩ := polar_code_laws r
  have h (b : Rc) := R.trans (polar_code_prod r.spine one (R.refl b))
    (R.trans (comm _ _) (mul1 _))
  exact ⟨h v.1,h v.2⟩

#print axioms ordered_mark
#print axioms ordered_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
