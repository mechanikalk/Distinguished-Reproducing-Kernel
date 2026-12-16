import ReturnGeoDirection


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

/-- Extract the nonzero skew part without division by two. -/
theorem ge_difference (r : ReturnsAt K e f o) {a : Rc}
    (moved : ¬ eqc (polar_code_star r.spine a) a) :
    let p := r.spine
    let b := polar_code_add p a (ng p (polar_code_star p a))
    eqc (polar_code_star p b) (ng p b) ∧ ¬ eqc b (Zc p) := by
  intro p b
  have R := polar_code_equivalence (Links K) e
  let s := polar_code_star p a
  obtain ⟨assoc,swap,add0,opp,_,_,_,_,_,sa,_,ss,_⟩ := polar_code_laws r
  constructor
  · have neg := R.trans (polar_code_star_neg r s) (polar_code_opposite p (ss a))
    exact R.trans (sa _ _) (R.trans (polar_code_sum p (R.refl s) neg)
      (R.trans (swap _ _) (R.symm (R.trans (polar_code_neg_add r a (ng p s))
        (polar_code_sum p (R.refl _) (polar_code_neg_neg r s))))))
  intro zero
  have start := R.trans (R.symm (add0 s)) (swap s (Zc p))
  have endZero := R.trans (swap (ng p s) s) (opp s)
  exact moved (R.trans start (R.trans (polar_code_sum p (R.symm zero) (R.refl s))
    (R.trans (assoc a (ng p s) s) (R.trans (polar_code_sum p (R.refl a) endZero) (add0 a)))))

/-- A nonzero direction passing the two measurements is equivalent
    to a scalar moved by the involution, even without a unit phase. -/
theorem ge_nonreal (r : ReturnsAt K e f o) :
    let p := r.spine
    let Z := Zc p
    (∃ u, ge_samples p u ∧ ¬ ordered_eq2 u (Z,Z)) ↔
      ∃ a, ¬ eqc (polar_code_star p a) a := by
  intro p Z
  have R := polar_code_equivalence (Links K) e
  constructor
  · rintro ⟨u,test,live⟩
    obtain ⟨sk,off⟩ := ge_direction r test
    exact ⟨u.1,fun fixed => live ⟨joint_no_double p (R.trans (R.symm fixed) sk),off⟩⟩
  rintro ⟨a,moved⟩
  obtain ⟨sk,nz⟩ := ge_difference r moved
  let b := polar_code_add p a (ng p (polar_code_star p a))
  exact ⟨(b,Z),(ge_samples_iff r _).mpr ⟨sk,R.refl Z⟩,fun zero => nz zero.1⟩

/-- Adding one square reading to the two skew readings recovers
    exactly the full ordered identities. -/
theorem ge_normalized (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let C := ordered_compact p
    let M := ordered_act p (ng p Ec)
    (∃ u, ge_samples p u ∧ eqc (C u (C u z)).2.1 (M (B (B z))).2.1) ↔
      ∃ d, ordered_products p d := by
  intro p U z B C M
  constructor
  · rintro ⟨u,sample,sq⟩
    exact (ordered_local r).mp ⟨u,ge_probe_motion r sample,sq⟩
  rintro ⟨d,good⟩
  have h := ge_skew_product r (good.1 U U) z
  exact ⟨d U,⟨(h z).1,(h (Zc p,Zc p,Ec)).1⟩,(good.2 U U z).2.1⟩

/-- The sample values are forced by the reproduced products. -/
theorem ge_selected (r : ReturnsAt K e f o) {d : Vec → Vec}
    (good : ordered_products r.spine d) :
    let p := r.spine
    let U := (Ec,Zc p)
    let u := d U
    ge_samples p u ∧ ¬ ordered_eq2 u (Zc p,Zc p) ∧
    ordered_phase p u.1 ∧ (∀ v, ordered_eq2 (d v) (ordered_scale p u.1 v)) ∧
    (∀ b, ordered_phase p b ↔ eqc b u.1 ∨ eqc b (ng p u.1)) ∧
    ∀ v x y,
      let A := fun z => ordered_compact p (d v) (ordered_boost p v z)
      let P := joint_positive p
      let H := joint_negative p
      eqc (P (A x) y) (ng p (P x (A y))) ∧ eqc (H (A x) y) (ng p (H x (A y))) := by
  intro p U u
  obtain ⟨ph,scale⟩ := (ordered_read r d).mp good
  let z := (Zc p,U)
  have h := ge_skew_product r (good.1 U U) z
  exact ⟨⟨(h z).1,(h (Zc p,Zc p,Ec)).1⟩,fun zero => ordered_phase_nonzero r ph zero.1,
    ph,scale,(ordered_phase_orientations r ph).2,fun v => ge_skew_product r (good.1 v v)⟩

#print axioms ge_difference
#print axioms ge_nonreal
#print axioms ge_normalized
#print axioms ge_selected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
