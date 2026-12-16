import ReturnRigidShift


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

/-- A loop at e and none at o force a third point t that cannot
    carry a loop. Turning t to o then gives a loop disjoint from t.
    Both rows at e are excluded, leaving that loop disjoint from e. -/
theorem rr_mixed (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) : False := by
  obtain ⟨f,t,ff,off,te,tf,bound⟩ := rr_two h neq fixed ee no
  have sym := h.1
  have nt : ¬ Q t t := by
    intro loop
    rcases rr_three h neq fixed ee no loop (sym _ _ te) (sym _ _ tf) loop with r|r|r
    · exact off ((r _).mp ee)
    · exact off (sym _ _ ((r _).mpr tf))
    exact off ((r _).mpr te)
  obtain ⟨D,y,d,ty,p,u,_,ue,_⟩ := rr_turn h neq fixed ee t
  have yo := p.resolve_left fun eq => nt ((d.edge ty ty).mpr (eq.symm ▸ ee))
  subst y
  have uu := (d.edge ue ue).mpr ee
  obtain ⟨miss,axis,_⟩ := rr_axis h neq fixed ee
  have dis : ¬ ∃ z, Q u z ∧ Q t z := by
    rintro ⟨z,uz,tz⟩
    obtain ⟨w,zw⟩ := d.left z
    exact miss ⟨w,(d.edge ue zw).mp uz,(d.edge ty zw).mp tz⟩
  have ru : Radial Q e u := by
    right
    rintro ⟨z,ez,uz⟩
    rcases bound z (sym _ _ ez) with row|eq
    · exact dis ⟨u,uu,(row u).mpr (sym _ _ uz)⟩
    subst z
    exact dis ⟨e,uz,te⟩
  rcases axis u ru with eq|eq
  · subst u
    exact dis ⟨e,ee,te⟩
  exact no (eq ▸ uu)

#print axioms rr_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
