import ScriptSignEntry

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

variable {A B C L : Rc} {u v w : V} {s t : W} {c : Bool} {D : W → W → Prop}

/-- The two forms use the same axis and the same recovered spatial pairing. -/
def joint_positive (p : Spine Q e f o) (x y : Sc × Sc × Sc) :=
  add p (mul p x.1 (star p y.1)) (ordered_h p x.2 y.2)

def joint_negative (p : Spine Q e f o) (x y : Sc × Sc × Sc) :=
  add p (mul p x.1 (star p y.1)) (neg p (ordered_h p x.2 y.2))

/-- False tests the hyperbolic signs, true the compact signs.
    The inputs are two arrows, with no functional or linearity requirement. -/
def joint_read (p : Spine Q e f o) (compact : Bool) (x a y b : Sc × Sc × Sc) :=
  let P := joint_positive p
  let N := joint_negative p
  eqc (P a y) (cond compact (neg p (P x b)) (P x b)) ∧
  eqc (N a y) (cond compact (N x b) (neg p (N x b)))

def joint_tests (p : Spine Q e f o) (compact : Bool)
    (D : (Sc × Sc × Sc) → (Sc × Sc × Sc) → Prop) :=
  let one := polar_code_one Q e
  let z := Z p
  ∀ x a y b, D x a → D y b →
    (y=(one,z,z) ∨ y=(z,one,z) ∨ y=(z,z,one)) → joint_read p compact x a y b

def joint_generator (p : Spine Q e f o) (compact : Bool) (d : Sc × Sc) :=
  cond compact (ordered_compact p d) (ordered_boost p d)

theorem joint_realize (r : ReturnsAt K e f o) (c : Bool) (v : V) (x y : W) :
    let G := joint_generator r.spine c v
    joint_read r.spine c x (G x) y (G y) := by
  obtain ⟨a,b,d,f⟩ := positive_forms_adjoints r v x y
  cases c
  · exact ⟨a,d⟩
  · exact ⟨b,f⟩

theorem joint_mul_zero (p : Spine (Links K) e f o) (a : Rc) :
    eqc (mul p a (Z p)) (Z p) ∧ eqc (mul p (Z p) a) (Z p) := by
  have z := polar_code_zero_read p
  obtain ⟨_,ra,ax,_⟩ := a.property
  exact ⟨⟨_,(polar_code_mul_read p ax z).mpr (p.times_zero_right ra),z⟩,
    _,(polar_code_mul_read p z ax).mpr (p.times_zero_left ra),z⟩

theorem joint_zeros (p : Spine (Links K) e f o) :
    eqc (star p (Z p)) (Z p) ∧ eqc (neg p (Z p)) (Z p) ∧ eqc (star p E) E := by
  have z := polar_code_zero_read p
  have a := polar_code_one_read (Links K) e
  exact ⟨⟨_,(polar_code_star_read p z).mpr (adjoint_zero p),z⟩,
    ⟨_,(polar_code_neg_read p z).mpr
    ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin),z⟩,
    _,(polar_code_star_read p a).mpr (adjoint_unit p),a⟩

theorem joint_no_double (p : Spine (Links K) e f o) {A : Rc}
    (same : eqc A (neg p A)) : eqc A (Z p) := by
  obtain ⟨x,ax,nx⟩ := same
  have zero : Origin (Links K) x := p.double_zero ⟨o,p.origin,(polar_code_neg_read p ax).mp nx⟩
  exact (polar_code_iff ax (polar_code_zero_read p)).mpr (p.pin zero)

#print axioms joint_positive
#print axioms joint_negative
#print axioms joint_read
#print axioms joint_tests
#print axioms joint_generator
#print axioms joint_realize
#print axioms joint_mul_zero
#print axioms joint_zeros
#print axioms joint_no_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
