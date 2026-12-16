import MotionFrameOrigin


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

/-- Reflections selected independently at different edges give the
    same row at a shared point. -/
theorem mf_glue (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o)
    (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) : SameRow (Links K) y z := by
  have ho := mf_origin h rot loc g
  have u := mf_full_contact h ho
  have cf := cover_at (mf_coverage h) (mf_orient h rot g) ho
    (fun _ => u.axis.pin (mf_active h)) (EdgeTest.second_live loc (mf_active h))
  have silent (v w : X) : Links K v o ↔ Links K w o :=
    ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  apply g.joint
  · intro i ri
    rcases mf_coverage h i ⟨_,ri,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,eu⟩
    · exact silent _ _
    obtain ⟨v,fv⟩ := m.1.1 f
    exact (a _ _ _ _ m eu fv).2.trans (b _ _ _ _ m eu fv).2.symm
  intro v rv
  rcases cf v ⟨_,rv,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,fv⟩
  · exact silent _ _
  obtain ⟨u,eu⟩ := m.1.1 e
  exact (a _ _ _ _ m eu fv).1.symm.trans (b _ _ _ _ m eu fv).1

theorem mf_exchange (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Bridge (Links K) (Links K) (ReflectsAt K e f) := by
  have total (x : X) : ∃ y, ReflectsAt K e f x y := by
    rcases mf_rows h (mf_origin h rot loc g) (mf_orient h rot g) x with z|⟨a,q⟩
    · have silent (u v : X) : Links K x u ↔ Links K x v :=
        ⟨fun k => (z _ k).elim,fun k => (z _ k).elim⟩
      exact ⟨x,fun _ _ _ _ _ _ _ => ⟨silent _ _,silent _ _⟩⟩
    obtain ⟨_,_,p,_⟩ := loc x a q
    exact ⟨_,p⟩
  have forward {x y z w : X} (a : ReflectsAt K e f x y) (b : ReflectsAt K e f z w)
      (xz : Links K x z) : Links K y w := by
    obtain ⟨u,v,p,q,k⟩ := loc x z xz
    exact links_swap ((mf_glue h rot loc g q b y).mp
      (links_swap ((mf_glue h rot loc g p a v).mp k)))
  refine ⟨total,?_,fun a b => ⟨forward a b,forward (reflect_symm a) (reflect_symm b)⟩⟩
  intro y
  obtain ⟨_,z⟩ := total y
  exact ⟨_,reflect_symm z⟩

theorem mf_return (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) : ReturnsAt K e f o := by
  have b := mf_exchange h rot loc g
  have ef := mark_exchange b
  have sw : RawSwap K e f := ⟨_,coupled_reflection b,ef,reflect_symm ef⟩
  have ho := mf_origin h rot loc g
  exact Release.contact_iff.mpr ⟨g,⟨o,e,fun eq => mf_active h (eq ▸ ho)⟩,
    mf_full_contact h ho,rot,sw⟩

#print axioms mf_glue
#print axioms mf_exchange
#print axioms mf_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
