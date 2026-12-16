import ReturnMidAddition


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

variable {R S T U V : X → X → Prop}


theorem mi_rows (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    SameRow (ProbeHit Q M) x y ↔ SameRow Q x y := by
  constructor
  · intro h z
    obtain ⟨t,tz⟩ := m.1.2.1 z
    exact (mi_read sym m tz).symm.trans ((h t).trans (mi_read sym m tz))
  intro h t
  obtain ⟨z,tz⟩ := m.1.1 t
  exact (mi_read sym m tz).trans ((h z).trans (mi_read sym m tz).symm)

theorem mi_align (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Aligned (ProbeHit Q M) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (mi_ray sym m) (mi_rows sym m)

theorem mi_line (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    LineMotion (ProbeHit Q M) T ↔ LineMotion Q T := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun l k => (mi_align sym m).symm.trans
      ((h.2.2 l k).trans (mi_align sym m))⟩
  intro h
  exact ⟨h.1,h.2.1,fun l k => (mi_align sym m).trans
    ((h.2.2 l k).trans (mi_align sym m).symm)⟩

theorem mi_line_join (a : LineMotion Q R) (b : LineMotion Q S) :
    LineMotion Q (Chain R S) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := a.1 x
    obtain ⟨z,yz⟩ := b.1 y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := b.2.1 z
    obtain ⟨x,xy⟩ := a.2.1 y
    exact ⟨x,y,xy,yz⟩
  rintro x z ⟨y,xy,yz⟩ k
  exact (a.2.2 xy k).trans (b.2.2 yz k)

/-- A column change initially conjugates the second motion. -/
theorem mi_conjugate (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (t : sc_pair (ProbeHit Q M) U V) :
    sc_pair Q U (Chain (Chain (Reverse M) V) M) := by
  refine ⟨(mi_line sym m).mp t.1,mi_line_join
    (mi_line_join (ro_inverse m).1 ((mi_line sym m).mp t.2.1)) m.1,?_⟩
  rintro x y u v xu ⟨b,⟨a,ay,ab⟩,bv⟩
  exact (mi_read sym m ay).symm.trans ((t.2.2 xu ab).trans (mi_read sym m bv))

/-- In a chart the entire paired symmetry relation is unchanged.
    The backwards direction uses the inverse probe to cancel the
    apparent conjugation, without assuming a separated carrier. -/
theorem mi_pairs (st : Start Q e f o) (m : sc_pair Q M N) :
    sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V := by
  have sym := (sx_env_of st).1
  constructor
  · intro h
    have t := mi_conjugate sym m h
    refine ⟨t.1,(mi_line sym m).mp h.2.1,?_⟩
    intro x y u v xu yv
    obtain ⟨a,ya⟩ := m.1.1 y
    obtain ⟨b,vb⟩ := m.1.1 v
    have q := sc_compare st t xu (show Chain (Chain (Reverse M) V) M a b from
      ⟨v,⟨y,ya,yv⟩,vb⟩) (ro_inverse m)
    exact (mi_read sym (ro_inverse m) ya).symm.trans
      (q.trans (mi_read sym (ro_inverse m) vb))
  intro h
  exact ⟨(mi_line sym m).mpr h.1,(mi_line sym m).mpr h.2.1,fun a b => sc_compare st h a b m⟩

#print axioms mi_rows
#print axioms mi_align
#print axioms mi_line
#print axioms mi_line_join
#print axioms mi_conjugate
#print axioms mi_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
