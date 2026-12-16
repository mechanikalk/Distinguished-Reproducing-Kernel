import ReturnHalfBase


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

/-- Bounds on the nonnegative cone suffice on the whole fixed line,
    since zero is itself a mark and bounds every nonpositive value. -/
theorem hr_fixed_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : Range.Unique K ↔ hr_bounded (Links K) e f := by
  apply Iff.trans (Range.unique_bound r)
  constructor
  · intro bound x ax
    rcases lub_total h s ax (adjoint_zero s.1.spine) with xo|ox
    · exact ⟨o,Projective.Mark.zero s.1.spine.origin,xo⟩
    exact bound x (lub_cone s ox)
  exact fun bound x sx => bound x (norm_square_fixed s.1.spine sx)

/-- Decay at every represented scale tests both the fixed-line bound
    and the strict exponent comparison. -/
theorem hr_thermal (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_bounded (Links K) e f ∧ b < a :=
  (rg_sharp r pos).trans (and_congr (hr_fixed_iff h s r) Iff.rfl)

theorem hr_thermal_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rg_decays K e f 3 2 ↔ hr_bounded (Links K) e f :=
  (hr_thermal h s r (a:=3) (b:=2) (Nat.le.step (Nat.le.refl))).trans
    ⟨And.left,fun bound => ⟨bound,Nat.le.refl⟩⟩

#print axioms hr_fixed_iff
#print axioms hr_thermal
#print axioms hr_thermal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
