import ReturnCutRecord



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


/-- Shift the probes of x by y and preserve the old hits. The new
    row a is allowed to have additional hits. -/
def sh_keep (Q : X → X → Prop) (x y a : X) :=
  ∀ v w, Q x v → IntrinsicSum Q y v w → Q a w

/-- Each argument can independently renew the comparison. A probe of
    the output has to survive both readings. The two output labels
    need not be identified in the test. -/
def sh_probe (K : X → X → X → Prop) (x y w : X) :=
  let Q := Links K
  (∃ a t, sh_keep Q x y a ∧ K a y t ∧ Q t w) ∧
  (∃ b u, sh_keep Q y x b ∧ K x b u ∧ Q u w)

/-- Select an old output by its observable incidence row. This
    construction has only the original compact table as parameter. -/
def sh_table (K : X → X → X → Prop) (x y z : X) :=
  (∃ a b, K a b z) ∧ ∀ w, Links K z w ↔ sh_probe K x y w

theorem sh_shift (p : Spine Q e f o) (g : RowChart Q e f o a y x) :
    sh_keep Q x y a :=
  fun v w hit add => ((row_test p).mp g v w add).mpr hit

theorem sh_away (p : Spine Q e f o) (g : sh_keep Q x y a)
    (back : IntrinsicSum Q y v o) : ¬ Q x v :=
  fun hit => p.origin a (p.symmetric (g v o hit back))

/-- Any successful one-way shift has an exact row representative. -/
theorem sh_exists (p : Spine Q e f o) (anc : Anchor Q e)
    (g : sh_keep Q x y a) : ∃ b, RowChart Q e f o b y x := by
  obtain ⟨v,yv⟩ := (negate_bridge p).left y
  exact (partner_domain p anc ((point_shift p _ _ _).mpr yv) x).mpr (sh_away p g yv)

theorem sh_distinct (p : Spine Q e f o) (ne : a≠b)
    (ha : IntrinsicSum Q y a u) (hb : IntrinsicSum Q y b v) : u≠v := by
  intro eq
  subst v
  have m := (sum_laws p).reversible
  exact p.thin (p.separate (m.back p.unit ha hb ident) (m.back p.upright ha hb ident)) ne

#print axioms sh_keep
#print axioms sh_probe
#print axioms sh_table
#print axioms sh_shift
#print axioms sh_away
#print axioms sh_exists
#print axioms sh_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
