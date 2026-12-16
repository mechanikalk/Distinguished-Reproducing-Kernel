import BinaryReturnDatum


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

/-- Necessity AND sufficiency on any returned realization of the
    graph. The same phase has to serve every direction, on both
    forms, and the response test has to hold at every point. -/
theorem br_joint (r : ReturnsAt K e i o) (s : Equivalent Q (Links K)) :
    br_datum Q ↔
    (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response K e i x (n+n+1) (m+m) w) ∧
    ∃ v, SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    (¬ ordered_eq2 (E,Z p) (Z p,Z p)) ∧
    ∃ I : Rc, ordered_phase p I ∧
      (∃ w s t, SameProbes (Links K) e e w e ∧ K w v s ∧ K v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : V, ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := (E,Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z))) := by
  constructor
  · intro d
    have ok := (cl_exact.mp ((br_all r s).mp d)).2
    obtain ⟨v,sv,fresh,_⟩ := st_one r e
    obtain ⟨turn,heat⟩ := (st_thermal r r.active sv fresh).mp
      ((st_test_iff r r.active sv fresh).mpr ok)
    refine ⟨heat,v,sv,fresh,?_,(st_operators r r.active sv fresh).mp turn⟩
    intro zero
    obtain ⟨x,ex,ox⟩ := zero.1
    have eq := (polar_code_unique (polar_code_one_read (Links K) e) ex).trans
      (polar_code_unique ox (polar_code_zero_read r.spine))
    exact r.active (eq.symm ▸ r.spine.origin)
  rintro ⟨heat,v,sv,fresh,_,pair⟩
  have turn := (st_operators r r.active sv fresh).mpr pair
  have test := (st_thermal r r.active sv fresh).mpr ⟨turn,heat⟩
  exact (br_all r s).mpr (cl_exact.mpr ⟨datum_full r.datum,
    (st_test_iff r r.active sv fresh).mp test⟩)

/-- The operators and the responses are conclusions from a single
    binary relation passing the return tests. -/
theorem br_operators (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ j, Partner A f j ∧ ∃ r : ReturnsAt A e j o,
    (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response A e j x (n+n+1) (m+m) w) ∧
    ∃ v, SameProbes (Links A) e e v e ∧ ¬ SameRow (Links A) v e ∧
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    (¬ ordered_eq2 ((polar_code_one (Links A) e),Z p) (Z p,Z p)) ∧
    ∃ I : (polar_code_carrier (Links A) e), ordered_phase p I ∧
      (∃ w s t, SameProbes (Links A) e e w e ∧ A w v s ∧ A v w t ∧ I.val s ∧ (neg p I).val t) ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ a : (polar_code_carrier (Links A) e × polar_code_carrier (Links A) e), ¬ ordered_eq2 a (Z p,Z p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := ((polar_code_one (Links A) e),Z p,Z p)
        (¬ eqc (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ eqc (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p (polar_code_one (Links A) e)) (B (B x)))) ∧
        ∀ x z,
          eqc (P (B x) z) (P x (B z)) ∧ eqc (P (C x) z) (neg p (P x (C z))) ∧
          eqc (N (B x) z) (neg p (N x (B z))) ∧ eqc (N (C x) z) (N x (C z)) ∧
          eqc (N (B (B x)) z) (N x (B (B z))) ∧ eqc (P (C (C x)) z) (P x (C (C z))) := by
  obtain ⟨j,pair,r⟩ := br_single h (br_once_of h rep)
  exact ⟨j,pair,r,(br_joint r h.1).mp ⟨e,f,o,h,rep⟩⟩

#print axioms br_joint
#print axioms br_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
