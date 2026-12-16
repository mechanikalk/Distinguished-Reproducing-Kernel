import JointAxes
import JointClash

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

/-- Read the complete image of the base. Its spatial part identifies
    the direction, including its magnitude. -/
theorem joint_at_base (r : ReturnsAt K e f o) (c : Bool) (v : V) :
    let z := Z r.spine
    ordered_eq3 (joint_generator r.spine c v (E,z,z)) (z,v) := by
  intro z
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have one := ordered_one r (R.refl E) v
  have nil := (joint_zeros p).2.1
  obtain ⟨_,_,right,_⟩ := polar_code_laws r
  have top : eqc (ordered_h p (z,z) v) z :=
    R.trans (polar_code_sum p (joint_mul_zero p _).2 (joint_mul_zero p _).2) (right z)
  cases c
  · exact ⟨top,one⟩
  · exact ⟨R.trans (polar_code_opposite p top) nil,one⟩

theorem joint_at_space (r : ReturnsAt K e f o) (c : Bool) (v w : V) :
    let z := Z r.spine
    ordered_eq2 (joint_generator r.spine c v (z,w)).2 (z,z) := by
  have a := (joint_mul_zero r.spine v.1).2
  have b := (joint_mul_zero r.spine v.2).2
  cases c
  · exact ⟨a,b⟩
  · exact ⟨a,b⟩

/-- No prescribed block. The two time readings force the time
    component to vanish at the base. -/
theorem joint_pin (r : ReturnsAt K e f o) {D : W → W → Prop}
    (test : joint_tests r.spine c D) {b : W}
    (step : D (E,Z r.spine,Z r.spine) b) :
    ordered_eq3 b (joint_generator r.spine c b.2 (E,Z r.spine,Z r.spine)) := by
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  have P := ordered_pair (Links K) e
  have zero := joint_clash r (test _ _ _ _ step step (.inl rfl)) (.inl (joint_time r b))
  have first := R.trans (R.symm (joint_axes r b).1) zero
  have eq : ordered_eq3 b (Z r.spine,b.2) := ⟨first,P.refl b.2⟩
  exact T.trans eq (T.symm (joint_at_base r c b.2))

theorem joint_top (r : ReturnsAt K e f o) {D : W → W → Prop}
    (test : joint_tests r.spine c D) {b x a : W}
    (step : D (E,Z r.spine,Z r.spine) b) (xa : D x a) :
    eqc a.1 (joint_generator r.spine c b.2 x).1 := by
  have R := polar_code_equivalence (Links K) e
  have compare := joint_compare r (test _ _ _ _ xa step (.inl rfl)) (joint_pin r test step)
  exact R.trans (R.symm (joint_axes r a).1)
    (R.trans compare (joint_axes r (joint_generator r.spine c b.2 x)).1)

/-- Only the three columns must be populated. -/
theorem joint_spatial_block (r : ReturnsAt K e f o) {D : W → W → Prop}
    (test : joint_tests r.spine c D) {b d j a : W} {w : V}
    (base : D (E,Z r.spine,Z r.spine) b)
    (left : D (Z r.spine,E,Z r.spine) d)
    (right : D (Z r.spine,Z r.spine,E) j) (xa : D (Z r.spine,w) a) :
    ordered_eq3 a (joint_generator r.spine c b.2 (Z r.spine,w)) := by
  let z := Z r.spine
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have u := joint_clash r (test _ _ _ _ xa left (.inr (.inl rfl)))
    (.inr ⟨(joint_spatial r a (E,z)).1,(joint_spatial r d w).2⟩)
  have v := joint_clash r (test _ _ _ _ xa right (.inr (.inr rfl)))
    (.inr ⟨(joint_spatial r a (z,E)).1,(joint_spatial r j w).2⟩)
  obtain ⟨_,s,t⟩ := joint_axes r a
  exact ⟨joint_top r test base xa, P.trans
    ⟨R.trans (R.symm s) u,R.trans (R.symm t) v⟩ (P.symm (joint_at_space r c b.2 w))⟩

#print axioms joint_at_base
#print axioms joint_at_space
#print axioms joint_pin
#print axioms joint_top
#print axioms joint_spatial_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
