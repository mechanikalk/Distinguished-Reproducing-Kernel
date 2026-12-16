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

/-- Lifting the probe symmetries suffices for the full two-step return.
    Freedom in a point stabilizer rules out early termination. The two
    required reversals lift directly, including the one fixing e. -/
theorem kp_orbit (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (lift : ∀ D, ProbeSymmetry Q D → Transport K D) (t : X) :
    TableReturnTo Q K e f o t ↔ Exhaustion Q e f o t := by
  have keep {x : X} (nx : ¬ Origin Q x) {D : X → X → Prop}
      (d : ProbeSymmetry Q D) (xx : D x x) : Remain Q (Transport K) x D :=
    ⟨lift D d,fun _ _ uv => probe_pencil p nx (d.2.2 uv xx)⟩
  constructor
  · rintro ⟨u,⟨_,_,scan,still⟩,row⟩
    have ue : u=e := p.axis (.inl rfl) row
    subst u
    rcases scan.classify p a eq with ⟨_,_,rfl⟩ | ⟨n,_,rfl⟩ | ⟨_,_,l,n,r,b,c,_⟩
    · exact (probe_freedom p e (fun D d => still D (lift D d.1))).elim
    · exact (probe_freedom p _ (fun D d => still D (keep (normal_live p n) d.1 d.2))).elim
    exact (full_walk_iff p (fun _ h => normal_live p h)).mpr ⟨_,_,_,l,n,r,b,c⟩
  intro g
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨v,w,l,m,b⟩ := (exhaustion_factors p a two).mp g
  obtain ⟨ne,nf,r⟩ := normal_axes p a
  have lf := normal_live p nf
  obtain ⟨D,d,ef,_⟩ := probe_exchange p
  obtain ⟨M,j,ee⟩ := probe_reflexive Q e
  obtain ⟨_,_,turn,move,half⟩ := full_reversal p e
  have first : Scan Q K (BackProjection Q e f o) e o t (Remain Q (Transport K) e) e v :=
    Scan.start.take ⟨M,lift M j,ee⟩ ⟨_,_,lift _ turn,move,half⟩
      ((start_projection p a two ne).mpr l)
  obtain ⟨_,_,silent,fix,step,rev⟩ := silent_reversal_live p lf r
  have last := first.take ⟨D,lift D d,ef⟩ ⟨_,_,keep p.unit silent fix,step,rev⟩
    ((normal_projection p a two ne nf r).mpr ⟨w,m,b⟩)
  exact ⟨e,⟨_,_,last,fun _ ⟨⟨_,q⟩,s⟩ _ _ h => quiet_pair p p.unit lf r q s h⟩,
    fun _ => Iff.rfl⟩

#print axioms kp_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
