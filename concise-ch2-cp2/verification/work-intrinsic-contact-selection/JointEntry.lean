import JointSelection
import JointClosure
import JointClosureGap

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

/-- A single input test selects the return and recovers the pair.
    These are simultaneous restrictions on the same comparisons. -/
theorem joint_entry (g : DiagonalClosed (Links K) K e f o)
    (one : ∀ a b, K e e a → K e e b → a=b)
    (bound : joint_bound K e f o) (hot : ¬ Temperature.Decays K e f 1 1)
    (four : positive_four K e f o)
    (responses : ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response K e f x (n+n+1) (m+m) w) :
    let p := g.1.spine
    ReturnsAt K e f o ∧ script_sign_history K ∧
    VerifiedBit K (ReturnsAt K e f o ∧ script_sign_history K) ∧
    Range.Early K (∀ x, Radial (Links K) e x → ∃ y, Times (Links K) e f y y x) ∧
    (∀ x, ∃ y, Range.Hull K (Growth.Stage K 1) y ∧ (∀ S, Range.Fixed K S → S y) ∧
      (x=y ∨ (Partner K y x ∧ OppositeContact (Links K) y x))) ∧
    ∃ D T : W → W → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
      joint_tests p false D ∧ joint_tests p true T ∧ joint_trace p D T ∧
      ∃ v a, ¬ ordered_eq2 v (Z p,Z p) ∧ ordered_phase p a ∧
        (∀ x y, D x y → ordered_eq3 y (ordered_boost p v x)) ∧
        (∀ x y, T x y → ordered_eq3 y (ordered_act p a (ordered_boost p v x))) ∧
        ordered_products p (ordered_scale p a) ∧
        ∀ sign, Transport (Dual (Links K) e sign) (ordered_geometry_action p a) ∧
          Transport (Projective.quadrance (Links K) e sign) (ordered_geometry_action p a) ∧
          Transport (Projective.spread (Links K) e sign) (ordered_geometry_action p a) := by
  intro p
  obtain ⟨r,hist⟩ := joint_selection.mpr ⟨g,one,bound,hot,four,responses⟩
  obtain ⟨⟨D,T,td,tt,hb,hc,tr⟩,_⟩ := (joint_pair_iff r).mp hist
  obtain ⟨v,a,nv,ph,b,c,_,products,_⟩ := joint_recover r td tt hb hc tr
  obtain ⟨_,_,eu,ut,hit⟩ := (ordered_geometry_double_pole r a).mp ph
  obtain ⟨_,_,_,_,measure,_⟩ := ordered_geometry_from_zero r eu ut hit
  refine ⟨r,hist,(r.source.verified _).mpr ⟨r,hist⟩,
    (Range.early_iff r _).mpr ((script_sign_squares_iff r).mp ((script_sign_history_iff r).mp hist)),
    ?_,D,T,td,tt,hb,hc,tr,v,a,nv,ph,b,c,products,measure⟩
  intro x
  obtain ⟨y,hull,all,same⟩ := joint_represent r hist x
  exact ⟨y,hull,all,same.imp_right (fun h => ⟨h.1,h.2.1⟩)⟩

/-- A closed witness of all input tests. The tests themselves
    are recorded, with the stronger script law failing at these marks. -/
theorem joint_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      let tests := DiagonalClosed (Links K) K e f o ∧
        (∀ a b, K e e a → K e e b → a=b) ∧
        joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
        positive_four K e f o ∧
        ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
          Temperature.Response K e f x (n+n+1) (m+m) w
      tests ∧ Range.Early K (VerifiedBit K tests) ∧
      ReturnsAt K e f o ∧ script_sign_history K ∧ ¬ Repeat.Law K e f o := by
  obtain ⟨X,K,e,f,o,r,_,_,_,hist,_,_,fail,_⟩ :=
    Concise.FieldModel.ScriptSignExamples.script_sign_model
  have t := joint_selection.mp ⟨r,hist⟩
  exact ⟨X,K,e,f,o,t,(Range.early_iff r _).mpr ((r.source.verified _).mpr t),r,hist,fail⟩

#print axioms joint_entry
#print axioms joint_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
