import ReturnBareMotion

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

variable {G J : X → X → Prop}

/-- The return source and the reference must be exchanged by
    the very same simultaneous motion. -/
theorem ws_motion_reverse (b : cpx_base Q e o M) (ko : M k o)
    (g : pmv_pair Q G G) (ek : G e k) : G k e := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts b
  obtain ⟨sym,step,_⟩ := pmx_restore b
  have ke := (step.2.2 _ _ ko).resolve_right
    (fun ⟨t,_,ot⟩ => zero t ot)
  obtain ⟨i,ki⟩ := g.1.1 k
  have al := (g.1.2.2 ki e).mp (g.1.aligned ek)
  have row := ge_touch al (sym _ _ ke) (g.2.2 ki ek ke)
  have eq := ((axis e (.inl rfl)).resolve_left ne).2 i row
  exact eq ▸ ki

/-- Agreement of paired motions at one live point propagates to
    every row. Thus the observed exchange squares to the identity. -/
theorem ws_motion_square (b : cpx_base Q e o M) (g : pmv_pair Q G J)
    (ek : G e k) (ke : G k e) (xy : G x y) (yz : G y z) : SameRow Q z x := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts b
  obtain ⟨sym,step,f,D,q,d,_⟩ := pmx_restore b
  have live := pmx_live sym step
  have out := ge_off sym (pmv_live d live) q
  obtain ⟨_,turns,_⟩ := rdr_geometry (cpx_read b)
  exact co_faithful sym zero live axis out turns.1
    (sc_double ((cpx_pairs b).1 G J g)) (sc_refl Q)
    live ⟨k,ek,ke⟩ rfl (fun _ => Iff.rfl) ⟨y,xy,yz⟩ rfl

/-- Equivalently one may use either half of a paired motion that
    exchanges the reference and the source. -/
theorem ws_exchange_iff (b : cpx_base Q e o M) :
    (∃ k G J, M k o ∧ pmv_pair Q G J ∧ G e k ∧ G k e) ↔ ws_motion Q e o M := by
  constructor
  · rintro ⟨k,G,J,ko,g,ek,ke⟩
    obtain ⟨sym,step,_⟩ := pmx_restore b
    have hit := (step.2.2 _ _ ko).resolve_right
      (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
    exact (ws_motion_iff b).mpr ((ws_positive_iff b).mp
      ⟨k,G,J,ko,g,⟨k,ek,hit⟩,⟨e,ke,sym _ _ hit⟩⟩)
  rintro ⟨k,G,ko,g,ek⟩
  exact ⟨k,G,G,ko,g,ek,ws_motion_reverse b ko g ek⟩

#print axioms ws_motion_reverse
#print axioms ws_motion_square
#print axioms ws_exchange_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
