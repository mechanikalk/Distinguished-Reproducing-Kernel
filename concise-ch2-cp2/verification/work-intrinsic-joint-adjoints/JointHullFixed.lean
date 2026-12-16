import JointHullPolar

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
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

open ScriptSign
variable {S : X → Prop}

/-- The central orbit and the two unit charts jointly characterize
    the new symmetry law, without marks in either test. -/
theorem joint_hull_history (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ x, ordered_grows K x) ∧
      ∀ x, Range.Hull K (Growth.Stage K 1) x ∨
        ∃ y, Range.Hull K (Growth.Stage K 1) y ∧ Partner K x y ∧
          OppositeContact (Links K) x y :=
  (script_sign_basis r).trans (and_congr Iff.rfl (joint_hull_coverage r))

/-- Every fixed state represents every point either directly or by its
    reciprocal polar point. All representatives can be taken at the
    first radial hull. No closure under taking reciprocals is needed. -/
theorem joint_hull_represent (law : Repeat.Law K e f o) (x : X) :
    ∃ y, Range.Hull K (Growth.Stage K 1) y ∧
      (∀ S, Range.Fixed K S → S y) ∧
      (x=y ∨ (Partner K y x ∧ OppositeContact (Links K) y x ∧
        ∀ z, Partner K y z → OppositeContact (Links K) y z → SameRow (Links K) x z)) := by
  have r := ((Repeat.criterion K).mp law).1
  rcases (joint_hull_coverage r).mp (script_sign_coverage law) x with hx|⟨y,hy,m,c⟩
  · exact ⟨x,hx,fun _ fix => Range.contains r fix 1 x hx,.inl rfl⟩
  obtain ⟨n,d⟩ := joint_hull_back r m c
  exact ⟨y,hy,fun _ fix => Range.contains r fix 1 y hy,
    .inr ⟨n,d,fun _ => joint_hull_row r n d⟩⟩

/-- On a table with complete unit classification, a fixed state is
    full exactly when every nonzero point of the first hull has some
    reciprocal representative in that state. -/
theorem joint_hull_fixed (r : ReturnsAt K e f o) (cov : UnitCoverage (Links K))
    (fix : Range.Fixed K S) :
    (∀ x, Range.Hull K (Growth.Stage K 1) x → ¬ Origin (Links K) x →
      ∃ y, S y ∧ Partner K x y ∧ OppositeContact (Links K) x y) ↔
    ∀ x, S x := by
  constructor
  · intro keep x
    rcases (joint_hull_coverage r).mp cov x with hx|⟨y,hy,m,c⟩
    · exact Range.contains r fix 1 x hx
    obtain ⟨n,d⟩ := joint_hull_back r m c
    obtain ⟨_,half,edge⟩ := c
    obtain ⟨z,sz,q,t⟩ := keep y hy (fun zero => zero _ (r.spine.symmetric edge))
    have row := joint_hull_row r n d q t
    obtain ⟨a,_,kx,_⟩ := Release.rises r x
    have kz := (r.rows.2.2 row row a).mp kx
    exact ((Range.fixed_iff r).mp fix).2.1 x z sz ((Range.same_radius r kx kz).mpr rfl).1
  intro all x _ nx
  obtain ⟨y,m,c⟩ := joint_hull_polar r nx
  exact ⟨y,all y,m,c⟩

/-- In the least fixed state, the entire gap to unrestricted
    uniqueness is closure under reciprocal contacts at stage one. -/
theorem joint_hull_unique (r : ReturnsAt K e f o) (cov : UnitCoverage (Links K)) :
    Range.Unique K ↔
    ∀ x, Range.Hull K (Growth.Stage K 1) x → ¬ Origin (Links K) x →
      ∃ y, Range.Generated K y ∧ Partner K x y ∧ OppositeContact (Links K) x y :=
  (Range.unique_iff r).trans (joint_hull_fixed r cov (Range.generated_fixed r)).symm

/-- Only the assertion that the actual reciprocals are generated
    carries this search cost. Their representation above is unconditional
    under the script law. -/
theorem joint_hull_search (law : Repeat.Law K e f o) :
    (∀ x, Range.Hull K (Growth.Stage K 1) x → ¬ Origin (Links K) x →
      ∃ y, Range.Generated K y ∧ Partner K x y ∧ OppositeContact (Links K) x y) ↔
    ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true :=
  (joint_hull_unique ((Repeat.criterion K).mp law).1 (script_sign_coverage law)).symm.trans
    (ScriptLimit.unique_markov law)

#print axioms joint_hull_history
#print axioms joint_hull_represent
#print axioms joint_hull_fixed
#print axioms joint_hull_unique
#print axioms joint_hull_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
