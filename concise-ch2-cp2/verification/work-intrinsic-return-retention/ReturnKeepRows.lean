import ReturnShiftSelection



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


variable {L A B : X → X → X → Prop}


/-- Move equal incidence rows onto the axis where the representative
    is unique. Transport the resulting equality back. -/
theorem kp_rows (w : Trial K e f o) (ne : ¬ Origin (Links K) e) :
    Transport K (SameRow (Links K)) := by
  have carry {x y : X} (h : SameRow (Links K) x y) (i z : X) :
      (K x i z ↔ K y i z) ∧ (K i x z ↔ K i y z) := by
    obtain ⟨u,⟨D,d,xu⟩,a⟩ := w.2.2.2.1 x
    obtain ⟨v,yv⟩ := d.1 y
    have b := Transport.links d
    have row : SameRow (Links K) u v := by
      intro k
      obtain ⟨j,jk⟩ := b.right k
      exact (b.edge xu jk).symm.trans ((h j).trans (b.edge yv jk))
    obtain rfl := w.2.2.1.regular ne w.2.1 a row
    obtain ⟨j,ij⟩ := d.1 i
    exact ⟨(d.2.2 xu ij z).trans (d.2.2 yv ij z).symm,
      (d.2.2 ij xu z).trans (d.2.2 ij yv z).symm⟩
  refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
  intro x y u v xu yv z
  exact (carry xu y z).1.trans (carry yv u z).2

theorem kp_variation (K : X → X → X → Prop) (e f o : X) :
    Transport (SaturatedRead K e f (JointRead K e f o)) (Variation K e f) := by
  have pull {x y u v z : X} (a : Variation K e f x u) (b : Variation K e f y v)
      (h : SaturatedRead K e f (JointRead K e f o) u v z) :
      SaturatedRead K e f (JointRead K e f o) x y z := by
    obtain ⟨i,j,l,r,k⟩ := h
    exact ⟨i,j,chain_at_prepend a l,chain_at_prepend b r,k⟩
  exact ⟨fun x => ⟨x,variation_self K e f x⟩,fun x => ⟨x,variation_self K e f x⟩,
    fun a b _ => ⟨pull a.symm b.symm,pull a b⟩⟩

theorem kp_bridge (v : Transport L (Variation K e f))
    (eq : Equivalent (Links K) (Links L)) : Bridge (Links K) (Links K) (Variation K e f) :=
  ⟨v.1,v.2.1,fun a b => (eq _ _).trans (((Transport.links v).edge a b).trans (eq _ _).symm)⟩

#print axioms kp_rows
#print axioms kp_variation
#print axioms kp_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
