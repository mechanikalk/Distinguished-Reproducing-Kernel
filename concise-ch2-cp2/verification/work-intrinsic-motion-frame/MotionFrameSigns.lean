import MotionFrameQuarter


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

/-- A comparison with nonzero left side determines its sign. -/
theorem mf_sign (p : Spine (Links K) e f o) {a b : Rc} {c s : Bool}
    (nz : ¬ eqc a (Z p)) (good : eqc a (cond c (neg p b) b)) :
    eqc a (cond s (neg p b) b) ↔ s=c := by
  have R := polar_code_equivalence (Links K) e
  have clash (left : eqc a b) (right : eqc a (neg p b)) : False :=
    nz (joint_no_double p (R.trans right (polar_code_opposite p (R.symm left))))
  refine ⟨fun other => ?_,fun eq => eq.symm ▸ good⟩
  cases c <;> cases s
  · rfl
  · exact False.elim (clash good other)
  · exact False.elim (clash other good)
  · rfl

/-- The base and its spatial image are sufficient. The two forms give
    opposite, individually unique signs for any nonzero direction. -/
theorem mf_opposite (r : ReturnsAt K e f o) (c : Bool) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let G := joint_generator p c v
    let x := (E,Z p,Z p)
    let y := (Z p,v)
    let P := joint_positive p
    let N := joint_negative p
    ∀ s : Bool,
      (eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y))) ↔ s=c) ∧
      (eqc (N (G x) y) (cond s (neg p (N x (G y))) (N x (G y))) ↔ s=(!c)) := by
  intro p G x y P N s
  have R := polar_code_equivalence (Links K) e
  have H := ordered_triple (Links K) e
  have nz : ¬ eqc (P (G x) y) (Z p) := by
    have aa := (joint_congr p (joint_at_base r c v) (H.refl y)).1
    obtain ⟨_,comm,add0,_⟩ := polar_code_laws r
    have nul := (joint_mul_zero p (polar_code_star p (Z p))).2
    have bb := R.trans (polar_code_sum p nul (R.refl (ordered_h p v v)))
      (R.trans (comm (Z p) _) (add0 _))
    exact fun bad => joint_nonzero r live (R.trans (R.symm (R.trans aa bb)) bad)
  have nn : ¬ eqc (N (G x) y) (Z p) := by
    intro bad
    have eq := R.trans (R.symm (joint_spatial r (G x) v).1) bad
    exact nz (R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p eq) (joint_zeros p).2.1))
  obtain ⟨l,h⟩ := joint_realize r c v x y
  refine ⟨mf_sign p nz l,mf_sign p nn ?_⟩
  cases c <;> exact h

theorem mf_live (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    {v : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    ¬ ordered_eq2 (ordered_scale r.spine i v) (Z r.spine,Z r.spine) := by
  intro h
  have P := ordered_pair (Links K) e
  have z : ordered_eq2 (ordered_scale r.spine (Z r.spine) v) (Z r.spine,Z r.spine) :=
    ⟨(joint_mul_zero r.spine v.1).2,(joint_mul_zero r.spine v.2).2⟩
  exact ordered_phase_nonzero r ph
    (joint_scale_pin r (joint_nonzero r live) (P.trans h (P.symm z)))

#print axioms mf_sign
#print axioms mf_opposite
#print axioms mf_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
