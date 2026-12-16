import ReturnSymCubeLaw
import ReturnSymCubePeak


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

/-- Only table entries occur. Read each mutual output in the unit
    column. Match that reading with the cross comparison of two
    reversed outputs. Their diagonal may read in either column. -/
def sy_cube_columns (K : X → X → X → Prop) (e o : X) :=
  ∃ h j, K h e j ∧ K j e o ∧
    ∀ x d, K x e d → K e x d → ∃ a s t u v,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧ K s s v ∧ (K d e v ∨ K d j v)

theorem sy_cube_columns_iff (r : ReturnsAt K e f o) :
    sy_cube_columns K e o ↔ cl_full K := by
  apply Iff.trans _ (sy_cube_full r)
  constructor
  · rintro ⟨h,j,he,je,read⟩
    refine ⟨h,j,he,je,?_⟩
    intro x d xe ex
    obtain ⟨a,s,t,u,v,ae,ea,st,de,ss,alt⟩ := read x d xe ex
    refine ⟨a,s,t,u,ae,ea,st,de,?_⟩
    rcases alt with dv|dj
    · obtain rfl := datum_functional r.datum _ _ _ _ de dv
      exact .inl (sy_cube_peak r (Cycle.flip r ae ea) st ss)
    exact .inr ⟨v,ss,dj⟩
  rintro ⟨h,j,he,je,read⟩
  refine ⟨h,j,he,je,?_⟩
  intro x d xe ex
  obtain ⟨a,s,t,u,ae,ea,st,de,alt⟩ := read x d xe ex
  rcases alt with rfl|⟨v,ss,dj⟩
  · exact ⟨a,s,s,u,u,ae,ea,st,de,st,.inl de⟩
  exact ⟨a,s,t,u,v,ae,ea,st,de,ss,.inr dj⟩

/-- Even requiring the test only outside an arbitrary finite set
    suffices. Choosing the singleton unit removes all diagonal inputs. -/
theorem sy_cube_off (r : ReturnsAt K e f o) {S : X → Prop} (fin : Batch S) :
    (∃ h j, K h e j ∧ K j e o ∧
      ∀ x d, (∀ y, S y → ¬ SameRow (Links K) x y) → K x e d → K e x d → ∃ a s t u v,
        K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧ K s s v ∧ (K d e v ∨ K d j v)) ↔
      cl_full K := by
  apply Iff.trans _ (sy_cube_columns_iff r)
  constructor
  · rintro ⟨h,j,he,je,read⟩
    refine ⟨h,j,he,je,?_⟩
    intro x d xe ex
    obtain ⟨y,ye,ey,fresh⟩ := cl_at r r.spine.unit xe ex fin
    exact read y d fresh ye ey
  rintro ⟨h,j,he,je,read⟩
  exact ⟨h,j,he,je,fun x d _ => read x d⟩

#print axioms sy_cube_columns
#print axioms sy_cube_columns_iff
#print axioms sy_cube_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
