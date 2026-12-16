import ReturnUnitLinkLevel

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
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {R : X → X → Prop}

/-- A constant row must take the unit value, by testing the blank
    column. It then cannot meet any contact because that would
    return the origin. -/
theorem mg_link_constant (p : Spine Q e f o)
    (blank : ∀ x, Origin R x ↔ Origin Q x)
    (neutral : ∀ {x y z}, Origin Q x ∨ Origin Q y → (K x y z ↔ z=e))
    (level : ∀ {x y z}, K x y z → (R x y ↔ z=o)) :
    ConstantRow K x z ↔ x=o ∧ z=e := by
  constructor
  · intro h
    have u := (neutral (.inr p.origin)).mp (h o)
    have zero : Origin R x := by
      intro y xy
      have zo := (level (h y)).mp xy
      exact p.unit ((u.symm.trans zo) ▸ p.origin)
    exact ⟨p.pin ((blank x).mp zero),u⟩
  rintro ⟨rfl,rfl⟩ y
  exact (neutral (.inl p.origin)).mpr rfl

/-- Read directed edges first. Taking their symmetric union creates
    no new contacts because the input is symmetric. -/
theorem mg_link_decode (p : Spine Q e f o)
    (sym : ∀ x y, R x y → R y x)
    (blank : ∀ x, Origin R x ↔ Origin Q x)
    (all : ∀ x y, ∃ z, K x y z)
    (neutral : ∀ {x y z}, Origin Q x ∨ Origin Q y → (K x y z ↔ z=e))
    (level : ∀ {x y z}, K x y z → (R x y ↔ z=o)) :
    Equivalent R (KernelEdges K) ∧ Equivalent R (Links K) := by
  have row {x z} : ConstantRow K x z ↔ x=o ∧ z=e :=
    mg_link_constant p blank neutral level
  have dir : Equivalent R (KernelEdges K) := by
    intro x y
    constructor
    · intro h
      obtain ⟨z,w⟩ := all x y
      exact ⟨z,e,w,row.mpr ⟨(level w).mp h,rfl⟩⟩
    rintro ⟨_,_,t,k⟩
    exact (level t).mpr (row.mp k).1
  exact ⟨dir,fun x y => ⟨fun h => .inl ((dir x y).mp h),
    fun k => k.elim (dir x y).mpr (fun l => sym _ _ ((dir y x).mpr l))⟩⟩

/-- Each face recovers its own contact level, on the original
    chart, for every exact response family. -/
theorem mg_links (st : Start Q e f o) (a : rf_exact Q A) :
    Equivalent Q (Links (rf_value Q A e)) ∧
    Equivalent (po_flip Q o) (Links (rf_partner Q A e)) := by
  have p := st.1.spine
  exact ⟨(mg_link_decode p (fun _ _ => p.symmetric) (fun _ => Iff.rfl)
    (fun x y => (pure_record_total st a x y).1)
    (fun z => (pure_record_zero st a z).1) (fun h => mg_link_value st a h)).2,
    (mg_link_decode p (mg_link_flip_symm p) (mg_link_flip_origin p)
    (fun x y => (pure_record_total st a x y).2)
    (fun z => (pure_record_zero st a z).2) (fun h => mg_link_partner st a h)).2⟩

#print axioms mg_link_constant
#print axioms mg_link_decode
#print axioms mg_links
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
