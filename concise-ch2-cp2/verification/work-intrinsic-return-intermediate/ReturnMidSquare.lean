import ReturnOrbitEntry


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg

/-- A square root of the opposite unit already has the skew sign. -/
theorem mi_root (r : ReturnsAt K e f o) {a : Rc}
    (sq : eqc (polar_code_mul r.spine a a) (ng r.spine Ec)) :
    ordered_phase r.spine a := by
  have p := r.spine
  obtain ⟨x,_,ax,_⟩ := a.property
  obtain ⟨b,_,nb,_⟩ := (ng p Ec).property
  have neg := (polar_code_neg_read p (polar_code_one_read _ _)).mp nb
  have xx := (polar_code_mul_read p ax ax).mp ((polar_code_ext.mp sq b).mpr nb)
  obtain ⟨y,ad,unit,opp⟩ := sy_skew p (geometry r).2.2.1 neg xx
  exact (ordered_phase_read r ax ((polar_code_neg_read p ax).mpr opp)).mpr
    ((Cycle.output_iff r).mpr ⟨ad,unit,opp⟩)

/-- Apply a product of two compact generators twice to the first
    spatial axis. Its two spatial readings are u₁² and u₁u₂. -/
theorem mi_square (r : ReturnsAt K e f o) (u : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let A := fun x => ordered_compact p u (ordered_compact p U x)
    ordered_eq2 (A (A z)).2 (ordered_scale p u.1 u) := by
  intro p U z A
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,add0,_,_,comm,mul1,_⟩ := polar_code_laws r
  obtain ⟨zs,_,es⟩ := joint_zeros p
  have h : eqc (ordered_h p u U) u.1 := R.trans (polar_code_sum p
    (R.trans (polar_code_prod p (R.refl u.1) es) (mul1 u.1))
    (R.trans (polar_code_prod p (R.refl u.2) zs) (joint_mul_zero p u.2).1)) (add0 _)
  let q := ordered_h p U U
  have t : eqc (ordered_h p (A z).2 U) (ng p u.1) := R.trans
    (ordered_h_linear r (ng p q) u U).1
    (R.trans (polar_code_mul_neg r q _) (polar_code_opposite p
      (R.trans (polar_code_prod p (ordered_mark r).1 h)
        (R.trans (comm _ _) (mul1 _)))))
  exact ordered_scale_congr p (R.trans (polar_code_opposite p t) (polar_code_neg_neg r _))
    ((ordered_pair _ _).refl u)

/-- The boost square fixes this spatial input on the measured components. -/
theorem mi_unit_square (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let S := fun x => B (B x)
    ordered_eq2 (S (S z)).2 U := by
  intro p U z B S
  have first := ordered_one r (ordered_mark r).1 U
  have val := ordered_h_congr p first ((ordered_pair _ _).refl U)
  exact ordered_one r ((polar_code_equivalence _ _).trans val (ordered_mark r).1) U

#print axioms mi_root
#print axioms mi_square
#print axioms mi_unit_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
