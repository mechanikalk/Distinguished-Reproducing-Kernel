import JointTrace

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

/-- The same phase matches the given relations and every ordered
    product. The direction and phase are inferred from their arrows. -/
theorem joint_recover (r : ReturnsAt K e f o) {D T : W → W → Prop}
    (td : ∀ x, ∃ y, D x y) (tt : ∀ x, ∃ y, T x y)
    (hb : joint_tests r.spine false D) (hc : joint_tests r.spine true T)
    (trace : joint_trace r.spine D T) :
    let p := r.spine
    ∃ v a, ¬ ordered_eq2 v (Z p,Z p) ∧ ordered_phase p a ∧
      (∀ x y, D x y → ordered_eq3 y (ordered_boost p v x)) ∧
      (∀ x y, T x y → ordered_eq3 y (ordered_act p a (ordered_boost p v x))) ∧
      (∀ x y, eqc (joint_positive p (ordered_act p a x) y) (neg p (joint_positive p x (ordered_act p a y))) ∧
        eqc (joint_negative p (ordered_act p a x) y) (neg p (joint_negative p x (ordered_act p a y)))) ∧
      ordered_products p (ordered_scale p a) ∧
      ∀ (vs : List V) (x : W),
        ordered_eq3 (vs.foldr (fun u => ordered_compact p (ordered_scale p a u)) x)
          (ordered_act p (vs.foldr (fun _ => mul p a) E) (vs.foldr (ordered_boost p) x)) := by
  intro p
  have P := ordered_pair (Links K) e
  have H := ordered_triple (Links K) e
  obtain ⟨v,b,_⟩ := (joint_classify r false D td).mp hb
  obtain ⟨w,d,_⟩ := (joint_classify r true T tt).mp hc
  have B := (b v).mpr (P.refl v)
  have C := (d w).mpr (P.refl w)
  obtain ⟨live,a,ph,eq⟩ := joint_trace_phase r (v:=v) (w:=w) B C trace
  have scale := fun u => P.refl (ordered_scale p a u)
  exact ⟨v,a,live,ph,B,fun x y xy => H.trans (C x y xy) (ordered_rotate r ph.1 eq x),
    ordered_skew r ph,ordered_words r ph scale,ordered_all_words r ph scale⟩

/-- The spatial cycle is equivalent to one working pair of total
    relations. No representation, direction or phase occurs in the test. -/
theorem joint_cycle (r : ReturnsAt K e f o) :
    ordered_cycle K ↔ ∃ D T : W → W → Prop,
      (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
      joint_tests r.spine false D ∧ joint_tests r.spine true T ∧ joint_trace r.spine D T := by
  let p := r.spine
  have P := ordered_pair (Links K) e
  have equiv := (ordered_cycle_iff r).trans (ordered_phase_iff r)
  constructor
  · intro cycle
    obtain ⟨a,ph⟩ := equiv.mp cycle
    let v := (E,Z p)
    let w := ordered_scale p a v
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,live,_⟩ := polar_code_laws r
    refine ⟨fun x y => y=ordered_boost p v x,fun x y => y=ordered_compact p w x,
      fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_,?_,joint_trace_build r (fun z => live z.1) ph⟩
    · rintro x _ y _ rfl rfl _
      exact joint_realize r false v x y
    rintro x _ y _ rfl rfl _
    exact joint_realize r true w x y
  rintro ⟨D,T,td,tt,b,d,tr⟩
  obtain ⟨_,a,_,ph,_⟩ := joint_recover r td tt b d tr
  exact equiv.mpr ⟨a,ph⟩

#print axioms joint_recover
#print axioms joint_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
