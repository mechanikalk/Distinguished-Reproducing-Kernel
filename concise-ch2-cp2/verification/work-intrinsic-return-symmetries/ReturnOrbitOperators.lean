import ReturnOrbitSingle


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


/-- One old point and its incident radial point suffice to test
    existence of the operator pairing, without naming a scalar. -/
theorem ro_operators (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (edge : Links K e a) :
    ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a) ↔
      ∃ d, ordered_products r.spine d := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨t,zero,h⟩ := (anchor_edge p.incidence p.moves anc ra).mp edge
  have neg : Plus (Links K) e f e a o := p.pin zero ▸ h
  refine (ro_square r ra).trans ⟨?_,?_⟩
  · rintro ⟨w,ww⟩
    obtain ⟨I,ph,_⟩ := nr_phase_code r (sy_skew p ab neg ww)
    exact ⟨ordered_scale r.spine I,(ordered_products_iff r _).mpr
      ⟨I,ph,fun _ => (ordered_pair (Links K) e).refl _⟩⟩
  rintro ⟨d,prod⟩
  obtain ⟨I,ph,_⟩ := (ordered_products_iff r d).mp prod
  obtain ⟨w,_,iw,_⟩ := I.property
  have na := (polar_code_neg_read p (polar_code_one_read (Links K) e)).mpr neg
  exact ⟨w,(polar_code_mul_read p iw iw).mp ((polar_code_ext.mp ph.2 a).mpr na)⟩

/-- For either form the mixed product is skew at every vector,
    with the same phase and the same choice of orientation. -/
theorem ro_mixed (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (edge : Links K e a) (keep : ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a)) :
    let p := r.spine
    ∃ I, ordered_phase p I ∧ ordered_products p (ordered_scale p I) ∧
      ∀ (v : Vec) (x y : Vec3),
        let C := ordered_compact p (ordered_scale p I v)
        let B := ordered_boost p v
        let P := joint_positive p
        let H := joint_negative p
        eqc (P (C (B x)) y) (ng p (P x (C (B y)))) ∧
        eqc (H (C (B x)) y) (ng p (H x (C (B y)))) := by
  intro p
  obtain ⟨d,h⟩ := (ro_operators r ra edge).mp keep
  obtain ⟨I,ph,_⟩ := (ordered_products_iff r d).mp h
  have prod := (ordered_products_iff r (ordered_scale p I)).mpr
    ⟨I,ph,fun _ => (ordered_pair (Links K) e).refl _⟩
  exact ⟨I,ph,prod,fun v => ge_skew_product r (prod.1 v v)⟩

#print axioms ro_operators
#print axioms ro_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
