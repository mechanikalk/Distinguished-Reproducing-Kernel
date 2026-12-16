import ReturnMidEntry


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

/-- With the first iterate read directly, the independent return of
    directions still supplies exactly a starting chart. -/
theorem ex_base :
    sc_base Q e o ∧ sx_return Q e ∧ sc_read Q e o (fun M => M) ↔ ∃ f, Start Q e f o := by
  constructor
  · rintro ⟨g,s,read⟩
    exact sc_plain.mp ⟨g,s,_,_,sc_first Q e,read⟩
  rintro ⟨f,st⟩
  exact ⟨sc_base_of st,sx_return_of st,sc_first_of st⟩

/-- Every motion taking the mark to the target effects the same
    reading in all frames. The target is radial by the motion law. -/
theorem ex_push (st : Start Q e f o) (m : sc_pair Q M N) (ea : M e a) :
    ∀ U V, sc_pair Q U V → ∀ b, U a b ↔ ∃ t v, U e t ∧ M t v ∧ SameRow Q v b := by
  have p := (start_iff.mp st).realizes.spine
  have ra := p.parallel_axis (sc_parallel p m) (sc_fixed p m) (.inl rfl) ea
  have center := (central_iff p).mpr ((commute_abelian p).mp st.2.1)
  intro U V g b
  have unique {t v w} (et : U e t) (tv : M t v) (aw : U a w) : v=w :=
    center _ _ (sc_parallel p m) (sc_parallel p g) (sc_fixed p m) (sc_fixed p g)
      a t v w ea et tv aw
  constructor
  · intro ab
    obtain ⟨t,et⟩ := g.1.1 e
    obtain ⟨v,tv⟩ := m.1.1 t
    exact ⟨t,v,et,tv,by rw [unique et tv ab]; exact fun _ => Iff.rfl⟩
  rintro ⟨t,v,et,tv,row⟩
  obtain ⟨w,aw⟩ := g.1.1 a
  have rw' := p.parallel_axis (sc_parallel p g) (sc_fixed p g) ra aw
  have row' : SameRow Q w b := unique et tv aw ▸ row
  exact (p.axis rw' (fun j => (row' j).symm)).symm ▸ aw

#print axioms ex_base
#print axioms ex_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
