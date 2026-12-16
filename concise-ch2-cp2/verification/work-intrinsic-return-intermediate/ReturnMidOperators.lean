import ReturnMidPure
import ReturnMidCentral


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

/-- The orbit extension requirement already supplies the local cycle.
    The remaining part of that requirement concerns roots of fixed norms. -/
theorem mi_growth_split (r : ReturnsAt K e f o) :
    (∃ x, mi_grow (Links K) x) ↔
      FixedRoots (Links K) e f ∧ ∃ u, mi_quarter r.spine u :=
  (exists_congr fun _ => mi_grow_iff r).trans ((ordered_expansion r).trans
    (and_congr Iff.rfl ((ordered_full r).trans (mi_quarter_full r).symm)))

/-- An operator from each side, from growth on the incidence relation.
    No generator, involution sign, scalar root or temperature response
    is supplied as an additional hypothesis. -/
theorem mi_operators (r : ReturnsAt K e f o) (growth : ∃ x, mi_grow (Links K) x) :
    let p := r.spine
    ∃ I, ordered_phase p I ∧ ¬ eqc (polar_code_star p I) I ∧
      mi_quarter p (I,Zc p) ∧ ordered_products p (ordered_scale p I) ∧
      ∀ v : Vec,
        let B := ordered_boost p v
        let C := ordered_compact p
        let S := fun x => B (B x)
        let A := fun x => C (ordered_scale p I v) (C v x)
        let base := (Ec,Zc p,Zc p)
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
        (∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
            eqc (H (A x) y) (ng p (H x (A y)))) ∧
        (¬ ordered_eq2 v (Zc p,Zc p) →
          ¬ eqc (S base).1 (Zc p) ∧ ¬ eqc (A base).1 (Zc p) ∧
          ∀ j, eqc (A base).1 (polar_code_mul p j (S base).1) ↔ eqc j I) := by
  intro p
  obtain ⟨u,q⟩ := ((mi_growth_split r).mp growth).2
  have ph := ((mi_quarter_iff r u).mp q).1
  have R := polar_code_equivalence (Links K) e
  have law := ordered_words r (d := ordered_scale p u.1) ph
    (fun _ => (ordered_pair _ _).refl _)
  refine ⟨u.1,ph,fun fixed => (ordered_phase_orientations r ph).1
    (R.trans (R.symm fixed) ph.1),(mi_quarter_iff r _).mpr ⟨ph,R.refl _⟩,law,?_⟩
  intro v
  have h := mi_pure r law v
  exact ⟨h.1,h.2,mi_ratio r ph⟩

#print axioms mi_growth_split
#print axioms mi_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
