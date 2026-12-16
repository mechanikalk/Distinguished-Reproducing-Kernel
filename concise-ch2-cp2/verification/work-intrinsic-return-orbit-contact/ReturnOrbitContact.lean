import ReturnOrbitCollapse
import ReturnOrbitPin
import ReturnLocalAway
import ReturnProbeOrbit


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
/-- A single contact inside a simultaneous orbit calibrates all the
radial matches. Only contacts of e need a turn. -/
def oc_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a) ∧
  ∃ G u f D, sc_pair Q G G ∧ G e u ∧ Q e u ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ oc_matches Q e o u D

/-- Neither mark distinctness nor alignment of displaced labels has
to be included in the contact test. The same displacement works. -/
theorem oc_source (p : oc_frame Q e o M) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨s,m,l,G,u,f,D,h,gu,eu,q,d,fe,r⟩ := p
  obtain ⟨ne,z,t⟩ := aw_direct s m l ⟨G,u,h,gu,eu,fun ne => (oc_pin s ne eu r).2⟩
    ⟨f,D,q,d,fe,oc_trials eu r⟩
  exact ⟨ne,z,t,cf_seed_of s m z t⟩

theorem oc_forward (p : oc_frame Q e o M) : cf_frame Q e o M := by
  obtain ⟨ne,z,t,g⟩ := oc_source p
  obtain ⟨s,m,_,G,u,f,D,h,gu,eu,q,d,fe,r⟩ := p
  have probe := (pc_probe g q d fe).mp ⟨G,u,h,gu,eu⟩
  refine ⟨s,m,?_,f,D,q,d,fe,(oc_trials eu r).1,probe⟩
  intro x y _ xe
  obtain ⟨a,A,v,xa,ea⟩ := t.1 x
  obtain ⟨w,ew⟩ := v.left e
  exact ⟨⟨a,A,v,xa,ea,fun eq => z w (eq ▸ (v.edge xa ew).mp xe)⟩,t.1 y⟩

/-- The previous frame supplies the simpler observations for every
contact used for calibration, at the very same e, o and M. -/
theorem oc_backward (p : cf_frame Q e o M) : oc_frame Q e o M := by
  obtain ⟨_,z,t,g⟩ := cf_unmarked p
  obtain ⟨s,m,_,f,D,q,d,fe,trial,obs⟩ := p
  obtain ⟨G,u,h,gu,eu⟩ := (pc_probe g q d fe).mpr obs
  have st : co_stage Q e o := ⟨s,z,⟨M,m⟩,t.1,co_axis trial⟩
  exact ⟨s,m,fun x _ => t.1 x,G,u,f,D,h,gu,eu,q,d,fe,
    oc_of_trials st d trial q fe eu⟩

theorem oc_marked : oc_frame Q e o M ↔ cf_frame Q e o M :=
  ⟨oc_forward,oc_backward⟩

#print axioms oc_frame
#print axioms oc_source
#print axioms oc_forward
#print axioms oc_backward
#print axioms oc_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
