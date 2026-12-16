import ReturnOrbitEntry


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

local notation "Sc" => polar_code_carrier Q e

/-- Reverse both spatial coordinates on the recovered homogeneous chart. -/
def mi_reflect (p : Spine Q e f o) (x : Sc × Sc × Sc) :=
  (x.1, ng p x.2.1, ng p x.2.2)

theorem mi_reflect_congr (p : Spine Q e f o) {x y : Sc × Sc × Sc} (h : ordered_eq3 x y) :
    ordered_eq3 (mi_reflect p x) (mi_reflect p y) :=
  ⟨h.1,polar_code_opposite p h.2.1,polar_code_opposite p h.2.2⟩

theorem mi_involution (r : ReturnsAt K e f o) (x : Vec3) :
    ordered_eq3 (mi_reflect r.spine (mi_reflect r.spine x)) x :=
  ⟨(polar_code_equivalence (Links K) e).refl _,polar_code_neg_neg r _,polar_code_neg_neg r _⟩

theorem mi_spatial (r : ReturnsAt K e f o) (x : Vec3) (v : Vec) :
    let p := r.spine
    eqc (ordered_h p (mi_reflect p x).2 v) (ng p (ordered_h p x.2 v)) :=
  (polar_code_equivalence (Links K) e).trans
    (polar_code_sum r.spine (polar_code_mul_neg r _ _) (polar_code_mul_neg r _ _))
    ((polar_code_equivalence (Links K) e).symm (polar_code_neg_add r _ _))

/-- In either slot the reflection exchanges the two forms exactly.
    Consequently the reflection is self-adjoint for each of them. -/
theorem mi_forms (r : ReturnsAt K e f o) (x y : Vec3) :
    let p := r.spine
    let J := mi_reflect p
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (J x) y) (H x y) ∧ eqc (P x (J y)) (H x y) ∧
      eqc (H (J x) y) (P x y) ∧ eqc (H x (J y)) (P x y) := by
  intro p J P H
  have E := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,_⟩ := polar_code_laws r
  have right (a b : Rc) : eqc (polar_code_mul p a (polar_code_star p (ng p b)))
      (ng p (polar_code_mul p a (polar_code_star p b))) :=
    E.trans (polar_code_prod p (E.refl a) (polar_code_star_neg r b))
      (E.trans (comm _ _) (E.trans (polar_code_mul_neg r _ _) (polar_code_opposite p (comm _ _))))
  have f := mi_spatial r x y.2
  have g : eqc (ordered_h p x.2 (J y).2) (ng p (ordered_h p x.2 y.2)) :=
    E.trans (polar_code_sum p (right _ _) (right _ _)) (E.symm (polar_code_neg_add r _ _))
  exact ⟨polar_code_sum p (E.refl _) f,polar_code_sum p (E.refl _) g,
    polar_code_sum p (E.refl _) (E.trans (polar_code_opposite p f) (polar_code_neg_neg r _)),
    polar_code_sum p (E.refl _) (E.trans (polar_code_opposite p g) (polar_code_neg_neg r _))⟩

/-- Precomposing by this same reflection exchanges the generators
    in every direction before any phase has been chosen. -/
theorem mi_generators (r : ReturnsAt K e f o) (v : Vec) (x : Vec3) :
    let p := r.spine
    let J := mi_reflect p
    let B := ordered_boost p v
    let C := ordered_compact p v
    ordered_eq3 (B (J x)) (C x) ∧ ordered_eq3 (C (J x)) (B x) := by
  intro p J B C
  have E := polar_code_equivalence (Links K) e
  have sp := (ordered_pair (Links K) e).refl (ordered_scale p x.1 v)
  have f := mi_spatial r x v
  exact ⟨⟨f,sp⟩,⟨E.trans (polar_code_opposite p f) (polar_code_neg_neg r _),sp⟩⟩

/-- The two forms alone uniquely recover the reflected vector. -/
theorem mi_reflection (r : ReturnsAt K e f o) (x z : Vec3) :
    let p := r.spine
    (∀ y, eqc (joint_positive p z y) (joint_negative p x y)) ↔ ordered_eq3 z (mi_reflect p x) := by
  intro p
  have E := polar_code_equivalence (Links K) e
  have h (y : Vec3) := (mi_forms r x y).1
  constructor
  · intro all
    have lt (y : Vec3) := E.trans (all y) (E.symm (h y))
    obtain ⟨a,b,c⟩ := joint_axes r z
    obtain ⟨d,f,g⟩ := joint_axes r (mi_reflect p x)
    exact ⟨E.trans (E.symm a) (E.trans (lt _) d),E.trans (E.symm b) (E.trans (lt _) f),
      E.trans (E.symm c) (E.trans (lt _) g)⟩
  intro eq y
  exact E.trans (joint_congr p eq ((ordered_triple (Links K) e).refl y)).1 (h y)

#print axioms mi_reflect
#print axioms mi_reflect_congr
#print axioms mi_involution
#print axioms mi_spatial
#print axioms mi_forms
#print axioms mi_generators
#print axioms mi_reflection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
