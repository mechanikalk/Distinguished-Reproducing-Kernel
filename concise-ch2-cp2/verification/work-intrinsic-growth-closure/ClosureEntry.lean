import ClosureDatum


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
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

/-- Every returned coordinate system on this table gets both signs and
    the product laws for one and the same scalar orientation. -/
theorem cl_dual (d : cl_datum K) (law : ReturnsAt K e f o) :
    let p := law.spine
      let P := joint_positive p
      let N := joint_negative p
      let base := (E,Z p,Z p)
      let zero := (Z p,Z p,Z p)
      (¬ ∀ x y, Adjoint (Links K) e f x y → x=y) ∧
      ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        (∀ j, ordered_phase p j ↔ eqc j i ∨ eqc j (neg p i)) ∧
        ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        let b := B (B base)
        let c := C (C base)
        ¬ ordered_eq3 b zero ∧ ¬ ordered_eq3 c zero ∧ ¬ ordered_eq3 b c ∧
        eqc b.1 (ordered_h p v v) ∧ eqc c.1 (neg p (ordered_h p v v)) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x y, eqc (N (B x) y) (neg p (N x (B y))) ∧
          eqc (N (B (B x)) y) (N x (B (B y))) ∧
          eqc (P (C x) y) (neg p (P x (C y))) ∧
          eqc (P (C (C x)) y) (P x (C (C y))) := by
  have input := (cl_return law).mp d
  obtain ⟨_,_,s,t,_,_,_,_,_,ne,adj,_⟩ := pp_two input
  obtain ⟨r,i,ph,ops⟩ := pp_squares input
  have prod := (ordered_products_iff r (ordered_scale r.spine i)).mpr
    ⟨i,ph,fun _ => (ordered_pair (Links K) e).refl _⟩
  exact ⟨fun all => ne (all s t adj),i,ph,prod,(ordered_phase_orientations r ph).2,ops⟩

theorem cl_geometry (d : cl_datum K) :
    ∃ e f o, let Q := Links K
      let L := Dual Q e false
      ReturnsAt K e f o ∧ Start Q e f o ∧ pr_basis Q e f o ∧
      Partners K L e f o ∧ sd_reproduce K L ∧ contact_least Q K e f o ∧
      Expands K K ∧ joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  obtain ⟨e,f,o,law⟩ := comparison_one.mp d.1
  exact ⟨e,f,o,law,lg_geometry (pp_local.mp ((cl_return law).mp d))⟩

/-- Record the input, the finite growth and two-point characterizations,
    and the readback law at any finite depth in the same table. -/
theorem cl_record (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔
      R (WholeComparison K) ∧ R (∃ h x, Links K h x ∧ cl_star K h) ∧
      R (cl_full K) ∧ R (∃ e f o, pp_input K e f o) ∧
      R (cl_datum K ↔ WholeComparison K ∧ cl_full K) ∧
      R (cl_datum K ↔ WholeComparison K ∧
        ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
      R (cl_datum K ↔ WholeComparison K ∧
        ∃ h x, Links K h x ∧ ∀ a, ∃ T, cl_larger K (fun z => z=h ∨ z=a) T) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    obtain ⟨_,_,_,r⟩ := comparison_one.mp d.1
    have put := fold_write r n
    exact ⟨put _ d.1,put _ d.2,put _ (cl_exact.mp d).2,put _ (cl_unmarked.mp d),
      put _ cl_exact,put _ cl_state,put _ cl_small,(fold_rules r n).1⟩
  exact fun h => ⟨fold_read n _ h.1,fold_read n _ h.2.1⟩

theorem cl_exists :
    ∃ (X : Type) (K : X → X → X → Prop), cl_datum K ∧
      (∀ n, fold_record K n (cl_datum K)) ∧
      ∀ (S : X → Prop) (n : Nat), Batch S → (∃ x, S x) →
        ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → cl_larger K (A k) (A (k+1)) := by
  obtain ⟨X,K,e,f,o,h,_⟩ := pp_existence
  have d := cl_unmarked.mpr ⟨e,f,o,h⟩
  have r := (pp_exact.mp h).1
  exact ⟨X,K,d,fun n => fold_write r n _ d,
    fun _ n => cl_history_at r (cl_exact.mp d).2 n⟩

#print axioms cl_dual
#print axioms cl_geometry
#print axioms cl_record
#print axioms cl_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
