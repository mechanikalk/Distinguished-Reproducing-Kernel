import MotionFrameSigns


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

/-- The sign is unique separately for either form, including when
    no test on the other form is requested. True denotes skew. -/
theorem mf_forced (r : ReturnsAt K e f o) (c : Bool) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let G := joint_generator p c v
    let P := joint_positive p
    let N := joint_negative p
    ∀ s : Bool,
      ((∀ x y, eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y)))) ↔ s=c) ∧
      ((∀ x y, eqc (N (G x) y) (cond s (neg p (N x (G y))) (N x (G y)))) ↔ s=(!c)) := by
  intro p G P N s
  obtain ⟨l,h⟩ := mf_opposite r c live s
  refine ⟨⟨fun all => l.mp (all _ _),?_⟩,⟨fun all => h.mp (all _ _),?_⟩⟩
  · rintro rfl x y
    exact (joint_realize r _ v x y).1
  intro eq x y
  subst s
  have good := (joint_realize r c v x y).2
  cases c <;> exact good

/-- A single trial simultaneously pins the original motions on the
    table, both linear generators, and the signs of all their readings. -/
theorem mf_generators (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let p := r.spine
    ∃ i : Rc, i.val z ∧ ordered_phase p i ∧
      (∀ x u, (M x u ∨ N x u) → ordered_geometry_action p i x u) ∧
      ordered_products p (ordered_scale p i) ∧
      ∀ v, let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        (∀ x y, joint_read p false x (B x) y (B y)) ∧
        (∀ x y, joint_read p true x (C x) y (C y)) ∧
        (∀ x, ordered_eq3 (C x) (ordered_act p i (B x))) ∧
        (¬ ordered_eq2 v (Z p,Z p) →
          joint_trace p (fun x y => y=B x) (fun x y => y=C x) ∧
          ∀ c : Bool, let G := cond c C B
            let P := joint_positive p
            let H := joint_negative p
            ∀ s : Bool,
              ((∀ x y, eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y)))) ↔ s=c) ∧
              ((∀ x y, eqc (H (G x) y) (cond s (neg p (H x (G y))) (H x (G y)))) ↔ s=(!c))) := by
  intro p
  obtain ⟨i,iz,ph,all⟩ := mf_both r m ez zt hit
  have sc := fun v => (ordered_pair (Links K) e).refl (ordered_scale p i v)
  refine ⟨i,iz,ph,all,ordered_words r ph sc,fun v =>
    ⟨joint_realize r false v,joint_realize r true _,ordered_rotate r ph.1 (sc v),?_⟩⟩
  intro live
  refine ⟨joint_trace_build r live ph,?_⟩
  intro c
  cases c
  · exact mf_forced r false live
  exact mf_forced r true (mf_live r ph live)

#print axioms mf_forced
#print axioms mf_generators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
