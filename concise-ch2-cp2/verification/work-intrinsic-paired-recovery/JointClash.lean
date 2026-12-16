import JointBasics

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

/-- Simultaneous signs annihilate each diagonal block. -/
theorem joint_clash (r : ReturnsAt K e f o) {x a y b : W}
    (read : joint_read r.spine c x a y b)
    (agree : let P := joint_positive r.spine
             let N := joint_negative r.spine
             let n := neg r.spine
             (eqc (N a y) (P a y) ∧ eqc (N x b) (P x b)) ∨
             (eqc (N a y) (n (P a y)) ∧ eqc (N x b) (n (P x b)))) :
    eqc (joint_positive r.spine a y) (Z r.spine) := by
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  apply joint_no_double p
  have flip {a b : Rc} (op : eqc a b) := polar_code_opposite p op
  cases c
  · obtain ⟨pos,hyp⟩ := read
    rcases agree with ⟨l,h⟩|⟨l,h⟩
    · exact R.trans (R.symm l) (R.trans hyp (flip (R.trans h (R.symm pos))))
    exact R.symm (R.trans (R.symm l) (R.trans hyp (R.trans (flip h)
      (R.trans (polar_code_neg_neg r _) (R.symm pos)))))
  obtain ⟨pos,hyp⟩ := read
  rcases agree with ⟨l,h⟩|⟨l,h⟩
  · exact R.trans pos (flip (R.symm (R.trans (R.symm l) (R.trans hyp h))))
  exact R.trans pos (R.symm (R.trans (R.symm l) (R.trans hyp h)))

theorem joint_congr (p : Spine Q e f o) {x a y b : Sc × Sc × Sc}
    (l : ordered_eq3 x a) (h : ordered_eq3 y b) :
    eqc (joint_positive p x y) (joint_positive p a b) ∧
    eqc (joint_negative p x y) (joint_negative p a b) :=
  let t := polar_code_prod p l.1 (polar_code_conj p h.1)
  let m := ordered_h_congr p l.2 h.2
  ⟨polar_code_sum p t m,polar_code_sum p t (polar_code_opposite p m)⟩

theorem joint_compare (r : ReturnsAt K e f o) {x a y b : W} {v : V}
    (read : joint_read r.spine c x a y b)
    (same : ordered_eq3 b (joint_generator r.spine c v y)) :
    eqc (joint_positive r.spine a y)
      (joint_positive r.spine (joint_generator r.spine c v x) y) := by
  have R := polar_code_equivalence (Links K) e
  have eq := (joint_congr r.spine ((ordered_triple (Links K) e).refl x) same).1
  have match' := (joint_realize r c v x y).1
  refine R.trans read.1 (R.trans ?_ (R.symm match'))
  cases c
  · exact eq
  · exact polar_code_opposite r.spine eq

#print axioms joint_clash
#print axioms joint_congr
#print axioms joint_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
