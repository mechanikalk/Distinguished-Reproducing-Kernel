import JointCancel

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- Two spatial comparisons at one input suffice. Both directions are
    arbitrary, and the hyperbolic direction only has to be nonzero. -/
theorem joint_phase (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s : Rc) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p w
    let x := (s,v)
    let M := ordered_act p (neg p E)
    (ordered_eq2 (C (B x)).2 (B (C x)).2 ∧
     ordered_eq2 (C (C x)).2 (M (B (B x))).2) ↔
      ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) := by
  intro p B C x M
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have T := ordered_triple (Links K) e
  let n := ordered_h p v v
  let m := neg p (ordered_h p v w)
  have nz := joint_nonzero r live
  constructor
  · rintro ⟨mix,square⟩
    change ordered_eq2 (ordered_scale p n w) (ordered_scale p m v) at mix
    change ordered_eq2 (ordered_scale p m w)
      (ordered_scale p (neg p E) (ordered_scale p n v)) at square
    obtain ⟨a,an,av⟩ := joint_ratio r nz mix
    refine ⟨a,⟨?_,?_⟩,av⟩
    · have inner := R.trans (ordered_h_congr p (P.refl v) av) (ordered_h_linear r a v v).2
      have h := R.trans an (polar_code_opposite p inner)
      have same := R.trans (R.symm (polar_code_neg_neg r (mul p (star p a) n)))
        (R.symm (polar_code_opposite p h))
      exact joint_scalar_cancel p nz (R.trans same (R.symm (polar_code_mul_neg r a n)))
    have l := P.trans (ordered_scale_congr p (R.refl m) av) (joint_factor r m a v)
    have h := joint_scale_pin r nz (P.trans (P.symm l) (P.trans square (joint_factor r (neg p E) n v)))
    obtain ⟨_,_,_,_,assoc,comm,_⟩ := polar_code_laws r
    exact joint_scalar_cancel p nz (R.trans (assoc a a n)
      (R.trans (polar_code_prod p (R.refl a) an) (R.trans h (comm n (neg p E)))))
  rintro ⟨a,ph,eq⟩
  have word := ordered_words r ph (fun u => P.refl (ordered_scale p a u))
  have cw := ordered_C_congr p eq (T.refl x)
  exact ⟨P.trans (ordered_C_congr p eq (T.refl (B x))).2
    (P.trans (word.1 v v x).2 (P.symm (ordered_B_congr p v cw).2)),
    P.trans (ordered_C_congr p eq cw).2 (word.2 v v x).2⟩

#print axioms joint_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
