import ReturnMidSurjAction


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
variable {x' y' z' w' u' v' : X}

theorem mi_surj_row_dec (p : Spine Q e f o) (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,d,h⟩ := p.cover y
  rcases axis_split p g.1 h.1 with rfl|ne
  · rcases axis_split p g.2.1 h.2.1 with rfl|ne
    · exact .inl (p.labels g h)
    exact .inr fun s => ne (p.incidence.coords p.moves g h s).2
  exact .inr fun s => ne (p.incidence.coords p.moves g h s).1

/-- Exact two-sided inverses on the original point names when names
    are separated. The motion need not be given as a function. -/
theorem mi_surj_points (du : Partners K L e f o) (sep : SeparatedRows (Links K))
    (m : ro_sign_motion K L D) :
    Bridge (Links K) (Links K) D ∧ ro_sign_motion K L (Reverse D) ∧
      RigidMap D ∧ (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
      (∀ x y, Chain (Reverse D) D x y ↔ x=y) := by
  have onto (z : X) : ∃ x, D x z := by
    obtain ⟨x,y,xy,h⟩ := mi_surj_onto du m z
    exact ⟨x,sep h ▸ xy⟩
  have b : Bridge (Links K) (Links K) D := ⟨m.1,onto,mi_surj_edge du m⟩
  have rigid := rigid_bridge sep sep b
  exact ⟨b,mi_surj_inverse du m onto,rigid,(rigid_iff b).mp rigid⟩

/-- Even asking for point surjectivity alone for all motions forces
    row separation. Collapse one entire row to a chosen name. -/
theorem mi_surj_iff (du : Partners K L e f o) :
    (∀ D, ro_sign_motion K L D → ∀ z, ∃ x, D x z) ↔ SeparatedRows (Links K) := by
  refine ⟨?_,fun sep _ m => (mi_surj_points du sep m).1.right⟩
  intro all x y row
  let R := SameRow (Links K)
  let D := fun a b => (R a y ∧ x=b) ∨ (¬ R a y ∧ a=b)
  have same {a b} (h : D a b) : R a b := by
    rcases h with ⟨r,rfl⟩|⟨_,rfl⟩
    · exact fun z => (r z).trans (row z).symm
    exact fun _ => Iff.rfl
  have m : ro_sign_motion K L D := by
    refine ⟨?_,fun h k =>
      (nx_echo_iff du).mpr (.inl (total_probe_rows links_swap (same h) (same k)))⟩
    intro a
    rcases mi_surj_row_dec (datum_returns_at du.1).spine a y with r|n
    · exact ⟨x,.inl ⟨r,rfl⟩⟩
    exact ⟨a,.inr ⟨n,rfl⟩⟩
  obtain ⟨a,h⟩ := all D m y
  exact h.elim (fun p => p.2) (fun p => (p.1 (same h)).elim)

/-- On these charts row separation is equivalent to a decision of
    equality as a proposition for each pair of names. -/
theorem mi_surj_split (r : ReturnsAt K e f o) :
    SeparatedRows (Links K) ↔ ∀ x y : X, x=y ∨ x≠y := by
  constructor
  · intro h x y
    rcases mi_surj_row_dec r.spine x y with row|n
    · exact .inl (h row)
    exact .inr fun e => n (by cases e; exact fun _ => Iff.rfl)
  intro split x y row
  exact (split x y).resolve_right (r.thin row)

theorem mi_surj_list (du : Partners K L e f o) {put : Nat → X}
    (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    ∀ D, ro_sign_motion K L D → ∀ z, ∃ x, D x z := by
  apply (mi_surj_iff du).mpr
  apply (mi_surj_split (datum_returns_at du.1)).mpr
  intro x y
  cases Nat.decEq (idx x) (idx y) with
  | isTrue h => exact .inl ((back x).symm.trans ((congrArg put h).trans (back y)))
  | isFalse h => exact .inr fun e => h (congrArg idx e)

#print axioms mi_surj_row_dec
#print axioms mi_surj_points
#print axioms mi_surj_iff
#print axioms mi_surj_split
#print axioms mi_surj_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
