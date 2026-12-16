import ReturnFibreDescent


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

/-- If no response exists, no finite list can exhaust the strictly
    better splits. The new witness can be kept apart by observable rows.
    Only finite induction on that particular list is used. -/
theorem fr_escape (r : ReturnsAt K e f o) (nx : x≠o)
    (gap : ∀ w, ¬ Temperature.Response K e f x 3 2 w)
    {S : X → Prop} (fs : Batch S) (g : fr_path K e f o x y d) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d ∧
      ∀ u, S u → ¬ SameRow (Links K) z u := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨U,finite,read⟩ := fs
  have result := finite (fun A => ∀ a i, fr_path K e f o x a i →
      ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j i ∧ j≠i ∧
      ∀ u, A u → ¬ SameRow (Links K) z u) (by
        intro a i path
        obtain ⟨z,j,h,l,k⟩ := fr_step r nx gap path
        exact ⟨_,_,h,l,k,fun _ q => q.elim⟩) (by
        intro A b ih a i path
        obtain ⟨z,j,h,l,k,fresh⟩ := ih a i path
        rcases mi_surj_row_dec p z b with row|miss
        · obtain ⟨w,u,step,le,lt,free⟩ := ih z j h
          refine ⟨w,u,step,norm_trans p anc le l,?_,?_⟩
          · intro eq
            subst i
            exact lt (norm_antisymm p le l)
          rintro v (av|rfl)
          · exact free v av
          intro wv
          have wz : SameRow (Links K) w z := fun q => (wv q).trans (row q).symm
          exact r.thin wz (fun eq => lt (fr_single r (eq ▸ step) h))
        refine ⟨z,j,h,l,k,?_⟩
        rintro v (av|rfl)
        · exact fresh v av
        exact miss)
  obtain ⟨z,j,h,l,k,fresh⟩ := result y d g
  exact ⟨z,j,h,l,k,fun u su => fresh u ((read u).mp su)⟩

#print axioms fr_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
