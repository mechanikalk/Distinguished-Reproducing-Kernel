import StateProbe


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

/-- Copy a single old comparison at a live old anchor. Both orders
    of the table and every probe are checked. The old entries persist
    on the same table. This collects *all* matching endpoints. -/
def st_step (K : X → X → X → Prop) (S : X → Prop) (x : X) :=
  Growth.Step K S x ∨ ∃ a y, S a ∧ S y ∧ ¬ Origin (Links K) y ∧
    SameProbes (Links K) a y x y ∧ ∀ z, (K a y z ↔ K x y z) ∧ (K y a z ↔ K y x z)

variable {S T : X → Prop}

theorem st_old (sx : S x) : st_step K S x := .inl (.inl sx)

theorem st_new (r : ReturnsAt K e f o) (sa : S a) (sy : S y) (ny : ¬ Origin (Links K) y)
    (same : SameProbes (Links K) a y x y) : st_step K S x :=
  .inr ⟨a,y,sa,sy,ny,same,cl_copy r same⟩

theorem st_two (r : ReturnsAt K e f o) (sy : S y) (ny : ¬ Origin (Links K) y) (x : X) :
    st_step K (st_step K S) x := by
  obtain ⟨v,nv,sv,all⟩ := st_sweep r y
  obtain ⟨w,sw,sx⟩ := all x
  exact st_new r (st_new r sy sy ny sw) (st_new r sy sy ny sv) nv sx

theorem st_three (whole : WholeComparison K) (live : ∃ x, S x) (x : X) :
    st_step K (st_step K (st_step K S)) x := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  obtain ⟨a,sa⟩ := live
  obtain ⟨y,ay⟩ := Escape.table_value r a a
  exact st_two r (.inl (.inr ⟨a,a,sa,sa,ay⟩)) (Temperature.diagonal r ay).2.2 x

/-- A fixed state containing even one point is the whole carrier.
    This formulation needs neither a decision of emptiness nor set equality. -/
theorem st_fixed (whole : WholeComparison K) :
    (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x) := by
  constructor
  · intro fix a sa x
    have down {T : X → Prop} (sub : ∀ t, T t → S t) (y : X) (hy : st_step K T y) : S y := by
      apply (fix y).mp
      rcases hy with (h|⟨i,j,hi,hj,k⟩)|⟨i,j,hi,hj,h⟩
      · exact st_old (sub y h)
      · exact .inl (.inr ⟨i,j,sub i hi,sub j hj,k⟩)
      exact .inr ⟨i,j,sub i hi,sub j hj,h⟩
    exact down (down (fun i => (fix i).mp)) x (st_three whole ⟨a,sa⟩ x)
  intro fill x
  refine ⟨?_,st_old⟩
  rintro ((sx|⟨i,_,si,_⟩)|⟨j,_,sj,_⟩)
  · exact sx
  · exact fill i si x
  exact fill j sj x

/-- Compare the two operators on the very same table. -/
theorem st_unique (whole : WholeComparison K) :
    (∃ S : X → Prop, (∃ a, S a) ∧ (∀ x, st_step K S x ↔ S x) ∧
      ∀ T : X → Prop, (∃ a, T a) → (∀ x, st_step K T x ↔ T x) → ∀ x, S x ↔ T x) ∧
    (∀ x, st_step K (fun _ => False) x ↔ False) ∧
    ∃ S : X → Prop, (∃ a, S a) ∧ (∀ x, Growth.Step K S x ↔ S x) ∧
      ∃ x, st_step K (st_step K S) x ∧ ¬ S x := by
  obtain ⟨e,f,_,r⟩ := comparison_one.mp whole
  obtain ⟨S,se,nf,fix⟩ := (Range.raw r).2
  refine ⟨⟨fun _ => True,⟨e,True.intro⟩,(st_fixed whole).mpr (fun _ _ _ => True.intro),?_⟩,
    (st_fixed whole).mpr (fun _ h _ => h),S,⟨e,se⟩,fix,?_⟩
  · rintro T ⟨a,ta⟩ hx x
    exact ⟨fun _ => (st_fixed whole).mp hx a ta x,fun _ => True.intro⟩
  exact ⟨f,st_two r se r.active f,nf⟩

#print axioms st_step
#print axioms st_old
#print axioms st_new
#print axioms st_two
#print axioms st_three
#print axioms st_fixed
#print axioms st_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
