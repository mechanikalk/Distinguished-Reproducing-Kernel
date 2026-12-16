import MotionFramePencil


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
local notation "mul" => polar_code_mul
local notation "star" => polar_code_star
local notation "add" => polar_code_add


/-- With the same projective direction, equal norm and vanishing
    symmetric part of the pairing select a quarter-turn exactly. -/
theorem mf_normal (r : ReturnsAt K e f o) {v w : V} {a : Rc}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine))
    (line : ordered_eq2 w (ordered_scale r.spine a v)) :
    let p := r.spine
    let H := ordered_h p
    (eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔ ordered_phase p a := by
  intro p H
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  let n := H v v
  have nz := joint_nonzero r live
  obtain ⟨_,_,_,_,assoc,comm,one,_⟩ := polar_code_laws r
  have la := R.trans (ordered_h_congr p line (P.refl v)) (ordered_h_linear r a v v).1
  have ra := R.trans (ordered_h_congr p (P.refl v) line) (ordered_h_linear r a v v).2
  have flip := R.trans (polar_code_mul_neg r a n) (R.symm (polar_code_opposite p la))
  have orth : eqc (H v w) (neg p (H w v)) ↔ eqc (star p a) (neg p a) :=
    ⟨fun g => joint_scalar_cancel p nz (R.trans (R.symm ra) (R.trans g (R.symm flip))),
      fun sk => R.trans ra (R.trans (polar_code_prod p sk (R.refl n)) flip)⟩
  have norm (sk : eqc (star p a) (neg p a)) :
      eqc (H w w) (neg p (mul p (mul p a a) n)) :=
    R.trans (ordered_h_congr p (P.refl w) line) (R.trans (ordered_h_linear r a w v).2
      (R.trans (polar_code_prod p sk la) (R.trans (polar_code_mul_neg r _ _)
        (polar_code_opposite p (R.symm (assoc a a n))))))
  have minus := R.trans (polar_code_mul_neg r E n)
    (polar_code_opposite p (R.trans (comm E n) (one n)))
  constructor
  · rintro ⟨zero,nn⟩
    have sk := orth.mp zero
    have eq := R.trans (R.symm (norm sk)) nn
    exact ⟨sk,joint_scalar_cancel p nz (R.trans (R.symm (polar_code_neg_neg r _))
      (R.trans (polar_code_opposite p eq) (R.symm minus)))⟩
  rintro ⟨sk,sq⟩
  have eq := R.trans (polar_code_prod p sq (R.refl n)) minus
  exact ⟨orth.mpr sk,R.trans (norm sk) (R.trans (polar_code_opposite p eq)
    (polar_code_neg_neg r n))⟩

theorem mf_orthogonal (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
    ∃ a : Rc, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) := by
  intro p H
  constructor
  · rintro ⟨common,other⟩
    obtain ⟨a,eq⟩ := (mf_line r live).mp common
    exact ⟨a,(mf_normal r live eq).mp other,eq⟩
  rintro ⟨a,ph,eq⟩
  exact ⟨(mf_line r live).mpr ⟨a,eq⟩,(mf_normal r live eq).mpr ph⟩

/-- The projected products on one vector are equivalent to three
    simultaneous tests involving only pairings. -/
theorem mf_cyclic (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s : Rc) :
    let p := r.spine
    let H := ordered_h p
    let B := ordered_boost p v
    let C := ordered_compact p w
    let x := (s,v)
    let minus := ordered_act p (neg p E)
    ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
      ordered_eq2 (C (B x)).2 (B (C x)).2 ∧
      ordered_eq2 (C (C x)).2 (minus (B (B x))).2 :=
  (mf_orthogonal r live).trans (joint_phase r live s).symm

#print axioms mf_normal
#print axioms mf_orthogonal
#print axioms mf_cyclic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
