import ReturnTriangleRecord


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Upper bounds on the self-adjoint line, using represented norms. -/
def lub_upper (Q : X → X → Prop) (e f : X) (U : X → Prop) (b : X) :=
  Adjoint Q e f b b ∧ ∀ x, U x → NormBelow Q e f x b

/-- Ordinary least-upper-bound property restricted to the fixed line.
    It supplies no function choosing bounds and no comparison of planes. -/
def lub_complete (Q : X → X → Prop) (e f : X) :=
  ∀ U : X → Prop, (∀ x, U x → Adjoint Q e f x x) → (∃ x, U x) →
    (∃ b, lub_upper Q e f U b) →
    ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b

/-- A strict gap cannot exclude all generated points. -/
def lub_dense (Q : X → X → Prop) (e f o : X) :=
  ∀ {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
    (∀ z, cb_constructible Q e f o z → NormLess Q e x z → NormLess Q e z y → False) → False

/-- Fixed points have identical lower comparisons on corresponding
    generated probes. No comparison of operations on new points occurs. -/
def lub_match (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) (x : X) (y : Y) :=
  Adjoint Q e f x x ∧ Adjoint R E F y y ∧
  ∀ {a b}, T a b → (NormLess Q e a x ↔ NormLess R E b y)

theorem lub_le (s : Start Q e f o) (p : NormLess Q e x y) : NormBelow Q e f x y :=
  (norm_test s.1.spine s.from_contact _ _).mp p.1

theorem lub_lt (s : Start Q e f o) (p : NormBelow Q e f x y) (n : x ≠ y) : NormLess Q e x y :=
  ⟨(norm_test s.1.spine s.from_contact _ _).mpr p,n⟩

theorem lub_total (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormBelow Q e f x y ∨ NormBelow Q e f y x := by
  have p := s.1.spine
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin ax.1 ay.1
  exact (positive_coverage_gap p add).mpr (cb_sign h s (norm_fixed_gap p ax ay add))

theorem lub_cases (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormLess Q e x y ∨ NormBelow Q e f y x := by
  have p := s.1.spine
  rcases lub_total h s ax ay with l|r
  · obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin ax.1 ay.1
    rcases p.split (norm_fixed_gap p ax ay add).1 with z|n
    · have eq := (norm_equal p add).mpr z
      exact .inr (eq ▸ norm_refl p ax.1)
    exact .inl (lub_lt s l ((norm_strict p add).mpr n))
  exact .inr r

theorem lub_absurd (s : Start Q e f o) (a : NormLess Q e x y) (b : NormBelow Q e f y x) :
    False := a.2 (norm_antisymm s.1.spine (lub_le s a) b)

#print axioms lub_upper
#print axioms lub_complete
#print axioms lub_dense
#print axioms lub_match
#print axioms lub_le
#print axioms lub_lt
#print axioms lub_total
#print axioms lub_cases
#print axioms lub_absurd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
