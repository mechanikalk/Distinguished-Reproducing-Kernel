import MotionFrameOrthogonal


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


/-- The symmetric part vanishes. The Hermitian pairing itself cannot
    vanish for these two directions. -/
theorem mf_real_part (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine))
    (perp : ∀ u, eqc (ordered_h r.spine u v) (Z r.spine) → eqc (ordered_h r.spine u w) (Z r.spine))
    (orth : eqc (ordered_h r.spine v w) (neg r.spine (ordered_h r.spine w v)))
    (norm : eqc (ordered_h r.spine w w) (ordered_h r.spine v v)) :
    let p := r.spine
    let b := ordered_h p v w
    eqc (ordered_split_trace p b) (Z p) ∧ ¬ eqc b (Z p) := by
  intro p b
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,opp,_⟩ := polar_code_laws r
  have sk := R.trans (R.symm (mf_hermitian r w v))
    (R.trans (R.symm (polar_code_neg_neg r _)) (R.symm (polar_code_opposite p orth)))
  have zero := R.trans (polar_code_sum p (R.refl b) sk) (opp b)
  let half := polar_code_inv p (add p E E)
  refine ⟨R.trans (polar_code_prod p zero (R.refl half)) (joint_mul_zero p half).2,?_⟩
  intro h
  have rev := R.trans (mf_hermitian r w v) (R.trans (polar_code_conj p h) (joint_zeros p).1)
  exact joint_nonzero r live (R.trans (R.symm norm) (perp w rev))

/-- There are exactly two results on each live direction. The same
    global pair of maps works for every direction at once. -/
theorem mf_two (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    {v : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    let j := ordered_scale p i v
    let k := ordered_scale p (neg p i) v
    ¬ ordered_eq2 j k ∧ ∀ w,
      ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
        eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
        ordered_eq2 w j ∨ ordered_eq2 w k := by
  intro p H j k
  have P := ordered_pair (Links K) e
  obtain ⟨ne,orient⟩ := ordered_phase_orientations r ph
  refine ⟨fun eq => ne (joint_scale_pin r (joint_nonzero r live) eq),?_⟩
  intro w
  refine (mf_orthogonal r live).trans ⟨?_,?_⟩
  · rintro ⟨a,h,g⟩
    rcases (orient a).mp h with pos|minus
    · exact .inl (P.trans g (ordered_scale_congr p pos (P.refl v)))
    exact .inr (P.trans g (ordered_scale_congr p minus (P.refl v)))
  rintro (left|right)
  · exact ⟨_,ph,left⟩
  exact ⟨_,ordered_phase_neg r ph,right⟩

/-- A single admissible pair of directions suffices for a solution
    of the global ordered identities. Conversely any live direction
    can then serve as the test. -/
theorem mf_test (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    (∃ w, (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
      ∃ d, ordered_products p d := by
  intro p H
  refine Iff.trans ?_ ((ordered_phase_iff r).symm.trans (ordered_full r))
  constructor
  · rintro ⟨w,test⟩
    obtain ⟨i,ph,_⟩ := (mf_orthogonal r live).mp test
    exact ⟨_,ph⟩
  rintro ⟨i,ph⟩
  exact ⟨_,(mf_orthogonal r live).mpr ⟨_,ph,(ordered_pair (Links K) e).refl _⟩⟩

/-- Simultaneous recovery from the input, with the very phase read
    at the original mark. The statement introduces no free operators. -/
theorem mf_solution (d : mf_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let H := ordered_h p
      ∃ i : Rc, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
          let w := ordered_scale p i v
          let B := ordered_boost p v
          let C := ordered_compact p w
          (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
          eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v) ∧
          eqc (ordered_split_trace p (H v w)) (Z p) ∧ ¬ eqc (H v w) (Z p) ∧
          (∀ x y, joint_read p false x (B x) y (B y)) ∧
          (∀ x y, joint_read p true x (C x) y (C y)) ∧
          (∀ x, ordered_eq3 (C x) (ordered_act p i (B x))) ∧
          joint_trace p (fun x y => y=B x) (fun x y => y=C x) := by
  obtain ⟨r,_,_,_,_,_,_,_,_,_,_,i,_,ph,_,products⟩ := mf_entry d
  have P := ordered_pair (Links K) e
  refine ⟨r,i,ph,products,?_⟩
  intro v live
  have scale := P.refl (ordered_scale r.spine i v)
  obtain ⟨perp,orth,norm⟩ := (mf_orthogonal r live).mpr ⟨_,ph,scale⟩
  obtain ⟨zero,ne⟩ := mf_real_part r live perp orth norm
  exact ⟨perp,orth,norm,zero,ne,joint_realize r false _,joint_realize r true _,
    ordered_rotate r ph.1 scale,joint_trace_build r live ph⟩

#print axioms mf_real_part
#print axioms mf_two
#print axioms mf_test
#print axioms mf_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
