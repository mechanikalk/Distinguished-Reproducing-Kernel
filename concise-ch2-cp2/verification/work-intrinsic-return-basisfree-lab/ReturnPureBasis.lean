import ReturnIntersectionMotion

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- Extend an ordered orthonormal pair to a change of axes. -/
theorem pure_change (s : Start Q e f o) (uu : Projective.pairing Q e u u e)
    (vv : Projective.pairing Q e v v e) (uv : Projective.pairing Q e u v o) :
    Transport (Projective.pairing Q e) (ReadAxes Q e f u v) := by
  have p := s.1.spine
  have a := s.from_contact
  obtain ⟨_,b,db,ub,rb⟩ := p.orbits.transitive u
  obtain ⟨_,z,_,_,eb,_⟩ := phase p a (cx_ab s) rb
    (axial_normal p rb (normal_image db ub (ix_normal s uu)))
  have d := compose_bridge z db.flip

  obtain ⟨_,jv⟩ := d.right v
  have n := normal_image d.flip jv (ix_normal s vv)
  have silent := (Reproduction.silent_iff p (normal_live p (ix_normal s uu))).mpr
    (square_zero_flip p uv)
  have perp : Same Q u o v := fun t r => ⟨fun g => (p.origin _ g).elim,fun g => (silent t r g).elim⟩
  have keep : PreservesProbes Q (Projective.pairing Q e) := by
    intro x y i j b z
    obtain ⟨_,_,l,_⟩ := pair_value p x y
    obtain ⟨_,_,r,_⟩ := pair_value p i j
    obtain rfl := (probe_equal p l r).mp b
    exact ⟨fun k => pair_unique p l k ▸ r,fun k => pair_unique p r k ▸ l⟩
  obtain ⟨_,m,ee,fj⟩ := second_action p a keep n
    (d.flip.same ⟨b,eb,ub⟩ (p.bridge_pin d.flip) jv perp)
  have g := compose_bridge (ix_pair_bridge s m) d
  exact ⟨axes_total p u v,axes_onto p g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ a,
    fun k w => axes_pair p a g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ k w⟩

#print axioms pure_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
