import BinaryReturnClass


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

/-- No phase or preferred direction is specified in this criterion. -/
theorem br_products (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e i x (n+n+1) (m+m) w := by
  have full : br_datum Q ↔ cl_full K :=
    (br_all r s).trans (cl_exact.trans ⟨And.right,fun t => ⟨datum_full r.datum,t⟩⟩)
  exact full.trans ((cl_star_iff r r.active).symm.trans ((cl_thermal r r.active).trans
    (and_congr (cl_products r r.active) Iff.rfl)))

theorem br_ceiling (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e i x (2^(k+1)+1) (2^(k+1)) w := by
  have full : br_datum Q ↔ cl_full K :=
    (br_all r s).trans (cl_exact.trans ⟨And.right,fun t => ⟨datum_full r.datum,t⟩⟩)
  exact full.trans ((cl_cycle_ceiling r r.active).trans
    (and_congr (cl_products r r.active) Iff.rfl))

/-- A single sign for the entire direction map. Neither
    linearity nor a phase is required of the map in the test. -/
theorem br_phase (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) (q : br_datum Q) :
    let p := r.spine
    (¬ ∀ x y, Adjoint (Links K) e i x y → x=y) ∧
    ∃ a, ordered_phase p a ∧ ordered_products p (ordered_scale p a) ∧
      ∀ d, ordered_products p d ↔ ∃ b,
        (polar_code_eq b a ∨ polar_code_eq b (polar_code_neg p a)) ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale p b v) := by
  obtain ⟨skew,a,ph,product,sign,_⟩ := cl_dual ((br_all r s).mp q) r
  exact ⟨skew,a,ph,product,fun d => (ordered_products_iff r d).trans
    (exists_congr fun b => and_congr (sign b) Iff.rfl)⟩

/-- All four adjoint identities and the response at every point
    still leave the simultaneous product constraint independent.
    No direction map at all, linear or otherwise, works here. -/
theorem br_signs_without_products :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧ ¬ br_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a := by
  obtain ⟨X,K,e,f,o,r,_,heat,_,_,_,gap⟩ := st_real
  obtain ⟨h,one,_,no⟩ := br_failure r gap
  have fail : ¬ ∃ d, ordered_products r.spine d := by
    intro d
    apply no
    refine (br_products r (fun _ _ => Iff.rfl)).mpr ⟨d,?_⟩
    intro x
    obtain ⟨w,hw⟩ := heat x
    exact ⟨1,1,w,Nat.zero_lt_succ _,Nat.lt_succ_self _,hw⟩
  exact ⟨X,K,e,f,o,r,h,one,no,positive_forms_adjoints r,heat,fail,
    fun ph => fail ((ordered_full r).mp ((ordered_phase_iff r).mpr ph))⟩

theorem br_products_without_heat :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    br_law (Links K) e f o ∧ rl_once (Links K) e o ∧ ¬ br_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w := by
  obtain ⟨X,K,e,f,o,r,_,dec,fail,turn,gap⟩ := st_skew
  obtain ⟨h,one,_,no⟩ := br_failure r gap
  obtain ⟨v,sv,fresh,_⟩ := st_one r e
  have idv := (st_turn_iff r r.active sv fresh).mp (turn e v r.active sv fresh).1
  have prod := (cl_products r (st_every r r.active sv fresh).1).mp idv
  exact ⟨X,K,e,f,o,r,h,one,no,prod,dec,fail⟩

#print axioms br_products
#print axioms br_ceiling
#print axioms br_phase
#print axioms br_signs_without_products
#print axioms br_products_without_heat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
