import ScriptSignImages

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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

local notation "Acts" => ((X → X → Prop) × (X → X → Prop))

/-- A finite nonempty history of linked transformations admits a new
    linked transformation which repeats to realize an old one. Both
    old endpoints must be met, with no freedom to rescale the labels. -/
def script_sign_history (K : X → X → X → Prop) :=
  ∀ S : Acts → Prop, Batch S → (∃ m, S m) → (∀ m, S m → LinkedPair K m.1 m.2) →
    ∃ A B, LinkedPair K A B ∧ ¬ S (A,B) ∧ ∃ m, S m ∧
      (∀ x y, m.1 x y → ∃ z, A x z ∧ A z y) ∧ (∀ x y, m.2 x y → ∃ z, B x z ∧ B z y)

/-- The new pair separates from every old pair on both inputs,
    at every live point. Its square gives exactly the observed rows. -/
theorem script_sign_enlarge (r : ReturnsAt K e f o) (joint : positive_joint K)
    {S : Acts → Prop} (batch : Batch S) (inh : ∃ m, S m)
    (old : ∀ m, S m → LinkedPair K m.1 m.2) :
    ∃ A B, LinkedPair K A B ∧
      (∀ m, S m → ∀ x, ¬ Origin (Links K) x →
        (∀ a b, A x a → m.1 x b → ¬ SameRow (Links K) a b) ∧
        (∀ a b, B x a → m.2 x b → ¬ SameRow (Links K) a b)) ∧
      ∃ m, S m ∧ (∀ x y, Chain A A x y ↔ SaturateRows (Links K) m.1 x y) ∧
                 (∀ x y, Chain B B x y ↔ SaturateRows (Links K) m.2 x y) := by
  have image := script_sign_image batch (fun m y => m.1 e y)
    (fun m h => (old m h).1.1 e) (fun m h _ _ => script_sign_mark_unique r (old m h))
  obtain ⟨l,hl⟩ := inh
  obtain ⟨t,et⟩ := (old l hl).1.1 e
  obtain ⟨U,V,z,y,uv,ez,zy,⟨m,hm,ey⟩,fresh⟩ :=
    script_sign_escape r joint r.spine.unit image
      ⟨t,⟨l,hl,et⟩,_,_,old l hl,et⟩
  obtain ⟨A,B,ab,az,_,left,right⟩ := script_sign_double r r.spine.unit (old m hm) ey uv ez zy
  refine ⟨A,B,ab,?_,m,hm,left,right⟩
  intro n hn x nx
  obtain ⟨u,eu⟩ := (old n hn).1.1 e
  have miss := fresh u ⟨n,hn,eu⟩
  exact ⟨fun _ _ a b same =>
    miss ((script_sign_determine r ab (old n hn) nx a b same).1 e _ _ az eu),
    fun _ _ a b same =>
    miss ((script_sign_determine r ab.swap (old n hn).swap nx a b same).2 e _ _ az eu)⟩

theorem script_sign_history_iff (r : ReturnsAt K e f o) :
    script_sign_history K ↔ positive_joint K := by
  constructor
  · intro history
    apply (script_sign_one_iff r r.spine.unit).mpr
    rintro y ⟨M,N,m,ey⟩
    obtain ⟨A,B,ab,_,d,eq,first,_⟩ := history _ (Release.single (M,N)) ⟨_,rfl⟩
      (by rintro _ rfl; exact m)
    change d=(M,N) at eq
    subst d
    obtain ⟨z,ez,zy⟩ := first e y ey
    exact ⟨_,_,z,ab,ez,zy⟩
  intro joint S batch inh old
  obtain ⟨A,B,ab,fresh,m,hm,left,right⟩ := script_sign_enlarge r joint batch inh old
  refine ⟨A,B,ab,?_,m,hm,fun i j h => (left i j).mpr ⟨j,h,fun _ => Iff.rfl⟩,
    fun i j h => (right i j).mpr ⟨j,h,fun _ => Iff.rfl⟩⟩
  intro h
  obtain ⟨u,eu⟩ := ab.1.1 e
  exact (fresh _ h e r.spine.unit).1 u u eu eu (fun _ => Iff.rfl)

#print axioms script_sign_history
#print axioms script_sign_enlarge
#print axioms script_sign_history_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
