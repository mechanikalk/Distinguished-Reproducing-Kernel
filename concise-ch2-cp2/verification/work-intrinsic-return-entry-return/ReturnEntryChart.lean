import ReturnEntryDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A first-component probe multiplies the reversed pairing on the
right by the adjoint of its value at the reference. On the reference
row this is the same test, even before scalar commutativity. -/
theorem ent_chart_read (h : cpx_base Q e o M) (p : Spine Q e f o)
    (rt : Radial Q e t) (v : Projective.pairing Q e y x t) :
    ent_same Q x y e t := by
  intro H J test
  have m := (cpx_pairs h).1 H J test
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨u,xu⟩ := m.1.1 x
  obtain ⟨b,ab⟩ := adjoint_exists p ((p.aligned_axis a).mp (m.1.aligned ea))
  obtain ⟨r,tb⟩ := p.product rt ab.1
  have read := pair_right p (sc_parallel p m) (sc_fixed p m) ea ab xu v tb
  have mark := pair_right p (sc_parallel p m) (sc_fixed p m) ea ab ea (p.unit_pair rt) tb
  have both := (pair_hit p read).trans (pair_hit p mark).symm
  exact (ent_row m xu).trans ((Iff.intro (h.1 u y) (h.1 y u)).trans
    (both.trans ((Iff.intro (h.1 t a) (h.1 a t)).trans (ent_row m ea).symm)))

/-- The normalization to e reverses the Hermitian pairing arguments. -/
theorem ent_chart (h : cpx_base Q e o M) (p : Spine Q e f o) :
    ent_kernel Q e x y t ↔ Projective.pairing Q e y x t := by
  obtain ⟨a,ra,v,only⟩ := pair_value p y x
  have read : ent_kernel Q e x y a := ⟨ra,ent_chart_read h p ra v⟩
  exact ⟨fun k => ent_unique h read k ▸ v,fun k => (only t k).symm ▸ read⟩

#print axioms ent_chart_read
#print axioms ent_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
