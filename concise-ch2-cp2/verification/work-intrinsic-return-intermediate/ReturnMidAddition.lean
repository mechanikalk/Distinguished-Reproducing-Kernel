import ReturnMidForms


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


theorem mi_origin (m : sc_pair Q M N) : Origin (ProbeHit Q M) x ↔ Origin Q x := by
  constructor
  · intro z y xy
    obtain ⟨u,uy⟩ := m.1.2.1 y
    exact z u ⟨y,uy,xy⟩
  rintro z _ ⟨y,_,xy⟩
  exact z _ xy

theorem mi_ray (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Radial (ProbeHit Q M) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,p,q⟩
    obtain ⟨v,zv⟩ := m.1.1 z
    exact ⟨v,(mi_read sym m zv).mp p,(mi_read sym m zv).mp q⟩
  rintro ⟨v,p,q⟩
  obtain ⟨z,zv⟩ := m.1.2.1 v
  exact ⟨z,⟨v,zv,p⟩,v,zv,q⟩

theorem mi_col (sym : ∀ x y, Q x y → Q y x) (h : SameRow Q t z) (x : X) :
    Q x t ↔ Q x z :=
  ⟨fun a => sym _ _ ((h x).mp (sym _ _ a)),fun a => sym _ _ ((h x).mpr (sym _ _ a))⟩

/-- Changing columns within their directions leaves every parallel
    comparison unchanged. -/
theorem mi_parallel (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Same (ProbeHit Q M) k x y ↔ Same Q k x y := by
  constructor
  · intro s z rz
    obtain ⟨u,uz⟩ := m.1.2.1 z
    obtain ⟨t,rt,row⟩ := (m.1.2.2 uz k).mpr ⟨_,rz,fun _ => Iff.rfl⟩
    obtain ⟨v,tv⟩ := m.1.1 t
    have row' : SameRow Q v z := by
      intro i
      obtain ⟨j,ji⟩ := m.2.1.2.1 i
      exact (m.2.2 tv ji).symm.trans ((row j).trans (m.2.2 uz ji))
    have q := (mi_read sym m tv).symm.trans
      ((s _ ((mi_ray sym m).mpr rt)).trans (mi_read sym m tv))
    exact (mi_col sym row' x).symm.trans (q.trans (mi_col sym row' y))
  intro s z rz
  obtain ⟨v,zv⟩ := m.1.1 z
  obtain ⟨t,rt,row⟩ := (m.1.2.2 zv k).mp ⟨_,(mi_ray sym m).mp rz,fun _ => Iff.rfl⟩
  have q := (mi_col sym row x).symm.trans ((s _ rt).trans (mi_col sym row y))
  exact (mi_read sym m zv).trans (q.trans (mi_read sym m zv).symm)

theorem mi_sum (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z := by
  apply exists_congr
  intro A
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact ⟨h.total,fun v => h.zero ((mi_origin m).mpr v),fun n s t a b =>
      (mi_parallel sym m).mp (h.compatible (fun g => n ((mi_origin m).mp g))
        ((mi_parallel sym m).mpr s) ((mi_parallel sym m).mpr t) a b)⟩
  intro h
  exact ⟨h.total,fun v => h.zero ((mi_origin m).mp v),fun n s t a b =>
    (mi_parallel sym m).mpr (h.compatible (fun g => n ((mi_origin m).mpr g))
      ((mi_parallel sym m).mp s) ((mi_parallel sym m).mp t) a b)⟩

#print axioms mi_origin
#print axioms mi_ray
#print axioms mi_col
#print axioms mi_parallel
#print axioms mi_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
