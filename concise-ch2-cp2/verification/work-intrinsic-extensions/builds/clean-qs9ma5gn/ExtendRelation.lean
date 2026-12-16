import ExtendFrame

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

theorem copy_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Copies F e o t ↔ PreservesRows F e o ∧ Radial (Links (Entries F)) e t ∧ F e t=o := by
  refine ⟨fun h => ⟨pair_rows_all r h,pair_partner r h⟩,?_⟩
  rintro ⟨rows,rt,et⟩ x y
  constructor
  · rintro ⟨rx,ry,z⟩
    have edge := (zero_cell F r x y).mp z
    obtain ⟨U,u,m⟩ := (seen_zero_shift r.source.diagonal.tests rx ry edge).mp
      (row_seen F r rows x rx (fun zx => zx y edge))
    exact ⟨U,(readout_iff F r).mpr u,m.imp (pair_from_point r rt et rx ry edge)
      (pair_from_point r rt et ry rx (r.spine.symmetric edge))⟩
  rintro ⟨U,u,v|v⟩
  · exact pair_output r rows rt et u v
  obtain ⟨ry,rx,w⟩ := pair_output r rows rt et u v
  exact ⟨rx,ry,(zero_cell F r _ _).mpr (r.spine.symmetric ((zero_cell F r _ _).mp w))⟩

theorem copy_two (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ t, Copies F e o t) ↔ TwoRows F e o := by
  apply Iff.trans _ (two_iff F r).symm
  constructor
  · rintro ⟨_,h⟩
    exact pair_rows_all r h
  intro rows
  obtain ⟨t,h⟩ := redo_partner F r
  exact ⟨t,(copy_iff F r).mpr ⟨rows,h⟩⟩

theorem extends_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Extends F e o t ↔
    ∀ U, RankTest.Readout F e o U → ∃ z, Intersects (Links (Entries F)) e U z := by
  constructor
  · intro all U u
    obtain ⟨c,x,y,q⟩ := all U u
    obtain ⟨z,_,hit⟩ := (survives_unit r q.1).2
    exact ⟨z,hit⟩
  intro all U u
  obtain ⟨z,h⟩ := all U u
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp u)
  obtain ⟨c,x,y,a,b,_⟩ := redo_cover r run h (show Entries F e t (F e t) from rfl)
  exact ⟨c,x,y,a,b⟩

theorem recover (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ t, Copies F e o t ∧ Extends F e o t) ↔ OrbitTest.Lift F e o := by
  constructor
  · rintro ⟨t,h,w⟩ U u M N g
    have meet : ∃ z, Intersects (Links (Entries F)) e U z := by
      rcases u with rfl|v
      · exact ⟨_,first_image F r⟩
      exact (extends_iff F r).mp w U v
    obtain ⟨x,a⟩ := meet
    obtain ⟨y,b⟩ := g.1.1 x
    exact ⟨⟨_,image_of a b⟩,report_of_image F r (pair_rows_all r h) u g (image_of a b)⟩
  intro h
  obtain ⟨t,c⟩ := (copy_two F r).mpr (lift_two F r h)
  exact ⟨_,c,(extends_iff F r).mpr (fun _ u => active_of_lift F h u)⟩

theorem criterion (F : X → X → X) : ExtensionTest.Test F e f o ↔ OrbitTest.Test F e f o :=
  ⟨fun h => ⟨h.1,(ExtensionTest.recover F ((ReflectionTest.local_iff F).mp h.1)).mp h.2⟩,
   fun h => ⟨h.1,(ExtensionTest.recover F ((ReflectionTest.local_iff F).mp h.1)).mpr h.2⟩⟩

#print axioms copy_iff
#print axioms copy_two
#print axioms extends_iff
#print axioms recover
#print axioms criterion
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
