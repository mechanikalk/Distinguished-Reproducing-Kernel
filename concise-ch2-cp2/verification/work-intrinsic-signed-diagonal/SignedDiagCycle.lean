import SignedDiagSigns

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "neg" => polar_code_neg

variable {s : Bool}

/-- On the three coordinate axes test exchange of the two sectors
    and skew-adjointness for a single form. -/
def sd_axis_checks (p : Spine Q e f o) (s : Bool)
    (F : (Sc × Sc × Sc) → (Sc × Sc × Sc) → Prop) :=
  let z := Z p
  let l := polar_code_one Q e
  (∀ b, F (l,z,z) b → eqc b.1 z) ∧
  (∀ y b, F y b → (y=(z,l,z) ∨ y=(z,z,l)) → ordered_eq2 b.2 (z,z)) ∧
  ∀ x a y b, F x a → F y b → (y=(l,z,z) ∨ y=(z,l,z) ∨ y=(z,z,l)) →
    sd_native p s x a y b

theorem sd_cycle_iff (r : ReturnsAt K e f o) :
    ordered_cycle K ↔ ∃ B C : W → W → Prop,
      (∀ x, ∃ y, B x y) ∧ (∀ x, ∃ y, C x y) ∧
      sd_axis_checks r.spine false B ∧ sd_axis_checks r.spine true C ∧
      joint_trace r.spine B C := by
  apply (joint_cycle r).trans
  constructor
  · rintro ⟨B,C,t,u,b,c,h⟩
    exact ⟨B,C,t,u,(sd_native_iff r false t).mp b,(sd_native_iff r true u).mp c,h⟩
  rintro ⟨B,C,t,u,b,c,h⟩
  exact ⟨B,C,t,u,(sd_native_iff r false t).mpr b,(sd_native_iff r true u).mpr c,h⟩

/-- The same phase matches all arrows and arbitrary finite words.
    Both other-form identities are outputs. -/
theorem sd_cycle_recover (r : ReturnsAt K e f o) {B C : W → W → Prop}
    (t : ∀ x, ∃ y, B x y) (u : ∀ x, ∃ y, C x y)
    (b : sd_axis_checks r.spine false B) (c : sd_axis_checks r.spine true C)
    (h : joint_trace r.spine B C) :
    let p := r.spine
    (∀ x a y d, B x a → B y d → joint_read p false x a y d) ∧
    (∀ x a y d, C x a → C y d → joint_read p true x a y d) ∧
    ∃ v i, ¬ ordered_eq2 v (Z p,Z p) ∧ ordered_phase p i ∧
      (∀ x y, B x y → ordered_eq3 y (ordered_boost p v x)) ∧
      (∀ x y, C x y → ordered_eq3 y (ordered_act p i (ordered_boost p v x))) ∧
      ordered_products p (ordered_scale p i) ∧
      ∀ (vs : List V) (x : W),
        ordered_eq3 (vs.foldr (fun w => ordered_compact p (ordered_scale p i w)) x)
          (ordered_act p (vs.foldr (fun _ => polar_code_mul p i) E) (vs.foldr (ordered_boost p) x)) := by
  have hb := (sd_native_iff r false t).mpr b
  have hc := (sd_native_iff r true u).mpr c
  obtain ⟨_,_,both⟩ := (joint_classify r false B t).mp hb
  obtain ⟨_,_,other⟩ := (joint_classify r true C u).mp hc
  obtain ⟨v,i,l,ph,g,k,_,products,words⟩ := joint_recover r t u hb hc h
  exact ⟨both,other,v,i,l,ph,g,k,products,words⟩

/-- On the real example both separated signs are witnessed.
    There is no way to couple native tests by the product trace. -/
theorem sd_cycle_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let A := polar_code_carrier (Links K) e
      let Y := A × A × A
      WholeComparison K ∧
      (∃ v : A × A, (¬ ordered_eq2 v (Z p,Z p)) ∧
        (¬ ordered_eq3 (ordered_boost p v (Z p,v)) (ordered_compact p v (Z p,v))) ∧
        ∀ s t skew : Bool, let G := joint_generator p s v
          let H := cond t (joint_positive p) (joint_negative p)
          (∀ x y, eqc (H (G x) y) (cond skew (neg p (H x (G y))) (H x (G y)))) ↔
            skew = cond s t (!t)) ∧
      (¬ ∃ B C : Y → Y → Prop, (∀ x, ∃ y, B x y) ∧ (∀ x, ∃ y, C x y) ∧
        sd_axis_checks p false B ∧ sd_axis_checks p true C ∧ joint_trace p B C) ∧
      ¬ sd_probe_repeat (Links K) e := by
  obtain ⟨X,K,e,f,o,r,w,_,_,st,_,miss,no⟩ := contact_real
  exact ⟨X,K,e,f,o,r,w,sd_sign_exists r,fun h =>
    miss ((contact_phase r (fun _ _ => Iff.rfl)).mpr ((sd_cycle_iff r).mpr h)),
    fun h => no ((sd_raw_iff st).mp h)⟩

#print axioms sd_axis_checks
#print axioms sd_cycle_iff
#print axioms sd_cycle_recover
#print axioms sd_cycle_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
