import ReturnContactSignTrace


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
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)


/-- Contraction against the observed direction cancels its nonzero
    norm. There is no need to choose a nonzero coordinate. -/
theorem ct_cancel (r : ReturnsAt K e f o) {v : Vec} {a b : Rc}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (eq : ordered_eq2 (ordered_scale r.spine a v) (ordered_scale r.spine b v)) :
    eqc a b := by
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  exact joint_scalar_cancel r.spine (joint_nonzero r live)
    (R.trans (R.symm (ordered_h_linear r a v v).1)
      (R.trans (ordered_h_congr r.spine eq (P.refl v)) (ordered_h_linear r b v v).1))

/-- The measured pair selects one orientation and therefore the
    extension to all directions. Uniqueness is in scalar-code equality. -/
theorem ct_orientation (r : ReturnsAt K e f o) {A B : Vec3 → Vec3 → Prop}
    (ta : ∀ x, ∃ a, A x a) (tb : ∀ x, ∃ b, B x b)
    {v w : Vec} (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (lw : ¬ ordered_eq2 w (Zc r.spine,Zc r.spine)) {s t i j : Bool}
    (oa : ct_samples r.spine A v s t) (ob : ct_samples r.spine B w i j)
    (read : joint_trace r.spine A B) :
    let p := r.spine
    t = !s ∧ i=t ∧ j=s ∧
    ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) ∧
      ordered_products p (ordered_scale p a) ∧
      (∀ b, ordered_eq2 w (ordered_scale p b v) ↔ eqc b a) ∧
      ∀ d, ordered_products p d → (ordered_eq2 (d v) w ↔
        ∀ x, ordered_eq2 (d x) (ordered_scale p a x)) := by
  intro p
  obtain ⟨st,it,js,a,ph,wa⟩ := ct_trace r ta tb lv lw oa ob read
  have P := ordered_pair (Links K) e
  refine ⟨st,it,js,a,ph,wa,ordered_words r ph (fun _ => P.refl _),?_,?_⟩
  · exact fun b => ⟨fun h => ct_cancel r lv (P.trans (P.symm h) wa),
      fun h => P.trans wa (P.symm (ordered_scale_congr p h (P.refl v)))⟩
  intro d law
  obtain ⟨b,_,all⟩ := (ordered_products_iff r d).mp law
  constructor
  · intro dv
    have ba := ct_cancel r lv (P.trans (P.symm (all v)) (P.trans dv wa))
    exact fun x => P.trans (all x) (ordered_scale_congr p ba (P.refl x))
  exact fun h => P.trans (h v) (P.symm wa)

#print axioms ct_cancel
#print axioms ct_orientation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
