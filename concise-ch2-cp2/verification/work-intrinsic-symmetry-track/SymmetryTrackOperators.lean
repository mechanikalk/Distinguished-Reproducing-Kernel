import SymmetryTrackDual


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

/-- Once the single-motion chart exists, the repeat test succeeds
    for this very mark if it succeeds for any admissible mark. -/
theorem sx_consistent (r : ReturnsAt K e f o) (s : Equivalent Q (Links K)) :
    rl_round Q e o ↔ sx_datum Q := by
  constructor
  · exact fun rep => sx_binary.mpr ⟨e,f,o,br_law_of r s,rep⟩
  intro q
  have d := (br_all r s).mp (sx_binary.mp q)
  exact (bn_move_round s e o).mpr ((rl_history r).mpr (cl_history r (cl_exact.mp d).2))

/-- The same repeat test controls products and the response
    condition simultaneously on the table computed at e. -/
theorem sx_products (st : Start Q e f o) :
    let A := Dual Q e true
    let r := (sx_dual st).1
    rl_round Q e o ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w := by
  obtain ⟨r,s,_⟩ := sx_dual st
  exact (sx_consistent r s).trans (sx_binary.trans (br_products r s))

/-- The compact and noncompact generators have opposite adjoint
    signs. Interchanging forms interchanges the signs. The
    phase relates their products at every nonzero direction. -/
theorem sx_operators (st : Start Q e f o) (rep : rl_round Q e o) :
    let A := Dual Q e true
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ I, ordered_phase p I ∧ ordered_products p (ordered_scale p I) ∧
      (∀ d, ordered_products p d ↔ ∃ b,
        (polar_code_eq b I ∨ polar_code_eq b (polar_code_neg p I)) ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale p b v)) ∧
      ∀ a, ¬ ordered_eq2 a (polar_code_zero p,polar_code_zero p) →
        let B := ordered_boost p a
        let C := ordered_compact p (ordered_scale p I a)
        let b := ((polar_code_one (Links A) e),polar_code_zero p,polar_code_zero p)
        (¬ polar_code_eq (N (B (B b)) b) (N (B b) (B b))) ∧
        (¬ polar_code_eq (P (C (C b)) b) (P (C b) (C b))) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (polar_code_neg p (polar_code_one (Links A) e)) (B (B x)))) ∧
        ∀ x z,
          polar_code_eq (P (B x) z) (P x (B z)) ∧ polar_code_eq (P (C x) z) (polar_code_neg p (P x (C z))) ∧
          polar_code_eq (N (B x) z) (polar_code_neg p (N x (B z))) ∧ polar_code_eq (N (C x) z) (N x (C z)) := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have d := sx_binary.mp ((sx_consistent r s).mp rep)
  obtain ⟨_,_,_,_,_,I,ph,_,prod,all⟩ := (br_joint r s).mp d
  have sign := (ordered_phase_orientations r ph).2
  refine ⟨I,ph,prod,?_,?_⟩
  · exact fun u => (ordered_products_iff r u).trans
      (exists_congr fun b => and_congr (sign b) Iff.rfl)
  intro a na
  obtain ⟨n,u,sq,adj⟩ := all a na
  refine ⟨n,u,sq,?_⟩
  intro x z
  obtain ⟨t,v,w,l,_⟩ := adj x z
  exact ⟨t,v,w,l⟩

#print axioms sx_consistent
#print axioms sx_products
#print axioms sx_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
