import ReturnExtEntry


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

/-- A sign is chosen independently for each form. False is self-adjoint. -/
def ct_law (p : Spine Q e f o) (H : Wc → Wc → Sc) (s : Bool)
    (x a y b : Wc) :=
  eqc (H a y) (cond s (ng p (H x b)) (H x b))

/-- Three positive columns and six individual negative readings.
    The last reading uses the measured displacement of the first axis.
    No single-valuedness, additivity or relation between signs is stipulated. -/
def ct_samples (p : Spine Q e f o) (A : Wc → Wc → Prop)
    (v : Sc × Sc) (s t : Bool) :=
  let y := polar_code_one Q e
  let z := Zc p
  let u := (y,z,z)
  let l := (z,y,z)
  let h := (z,z,y)
  let P := ct_law p (joint_positive p) s
  let H := ct_law p (joint_negative p) t
  ∃ b d j g, A u b ∧ ordered_eq2 b.2 v ∧ A l d ∧ A h j ∧ A (z,b.2) g ∧
    (∀ x a, A x a → P x a u b ∧ P x a l d ∧ P x a h j) ∧
    H u b u b ∧ H l d l d ∧ H l d h j ∧ H h j l d ∧ H h j h j ∧ H (z,b.2) g u b

/-- The two sign choices can agree at the crossed reading only if
    the image of the time basis vector has no spatial component. -/
theorem ct_same (r : ReturnsAt K e f o) (s : Bool) (b g : Vec3) :
    let p := r.spine
    let z := Zc p
    let u := (Ec,z,z)
    let q := (z,b.2)
    ct_law p (joint_positive p) s q g u b →
    ct_law p (joint_negative p) s q g u b →
    ordered_eq2 b.2 (z,z) := by
  intro p z u q pp hh
  have R := polar_code_equivalence (Links K) e
  have t := (joint_time r g).1
  have w := (joint_spatial r b b.2).2
  have n : eqc (joint_positive p q b) z := by
    apply joint_no_double p
    cases s
    · exact R.trans (R.symm pp) (R.trans (R.symm t) (R.trans hh w))
    exact R.symm (R.trans (R.symm pp) (R.trans (R.symm t)
      (R.trans hh (R.trans (polar_code_opposite p w) (polar_code_neg_neg r _)))))
  obtain ⟨_,swap,add0,_,_,_,_,_,_,_,_,_,_,_,aniso,_⟩ := polar_code_laws r
  have drop := R.trans (polar_code_sum p (joint_mul_zero p (polar_code_star p b.1)).2
    (R.refl (ordered_h p b.2 b.2))) (R.trans (swap _ _) (add0 _))
  exact aniso b.2.1 b.2.2 (R.trans (R.symm drop) n)

theorem ct_cross (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    {v : Vec} {s t : Bool} (obs : ct_samples r.spine A v s t) :
    ordered_eq2 v (Zc r.spine,Zc r.spine) ∨ t = !s := by
  obtain ⟨b,_,_,g,_,bv,_,_,q,pos,_,_,_,_,_,last⟩ := obs
  have P := ordered_pair (Links K) e
  have equal (h : t = s) : ordered_eq2 v (Zc r.spine,Zc r.spine) := by
    subst t
    exact P.trans (P.symm bv) (ct_same r s b g (pos _ _ q).1 last)
  cases s <;> cases t
  · exact .inl (equal rfl)
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (equal rfl)

#print axioms ct_law
#print axioms ct_samples
#print axioms ct_same
#print axioms ct_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

