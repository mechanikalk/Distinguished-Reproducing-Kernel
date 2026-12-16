import LocalRepeat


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

/-- One comparison suffices to recover the full contact test. -/
theorem lg_contacts (axis : AxisOrbit K e o) (ho : Origin (Links K) o)
    (pt : Partner K e t) (et : Links K e t) : ContactTest K e o := by
  intro x ax
  rcases axis.1 x ax with eq|px
  · exact .inl ⟨eq,fun p => p.live (fun z => z t et) (eq.symm ▸ ho)⟩
  obtain ⟨v,pv,xv⟩ := lg_move et pt px
  refine .inr ⟨_,pv,xv,?_⟩
  intro y ay yv
  have py := (axis.1 y ay).resolve_left (fun eq => ho v (eq ▸ yv))
  exact (axis.2 _ _ py px).resolve_right (fun no => no ⟨_,yv,xv⟩)

theorem lg_rows (h : ContactTest K e o) (ho : Origin (Links K) o)
    (a : Orient K e) (x : X) : Origin (Links K) x ∨ ∃ y, Links K x y := by
  obtain ⟨v,⟨_,tr,xv⟩,al⟩ := a x
  have br := Transport.links tr
  rcases h v al with p|⟨t,_,vt,_⟩
  · exact .inl ((br.origin xv).mpr (p.1.symm ▸ ho))
  obtain ⟨y,yt⟩ := br.right t
  exact .inr ⟨_,(br.edge xv yt).mpr vt⟩

/-- Reflections selected independently at different edges give the
    same row at a shared point. -/
theorem lg_glue (h : ContactTest K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (rot : Orient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o)
    (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) : SameRow (Links K) y z := by
  have cf := cover_at h.axis.1 rot ho
    (fun _ => h.axis.pin ne) (EdgeTest.second_live loc ne)
  have silent (v w : X) : Links K v o ↔ Links K w o :=
    ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  apply g.joint
  · intro i ri
    rcases h.axis.1 i ⟨_,ri,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,eu⟩
    · exact silent _ _
    obtain ⟨v,fv⟩ := m.1.1 f
    exact (a _ _ _ _ m eu fv).2.trans (b _ _ _ _ m eu fv).2.symm
  intro v rv
  rcases cf v ⟨_,rv,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,fv⟩
  · exact silent _ _
  obtain ⟨u,eu⟩ := m.1.1 e
  exact (a _ _ _ _ m eu fv).1.symm.trans (b _ _ _ _ m eu fv).1

theorem lg_exchange (h : ContactTest K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) (rot : Orient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Bridge (Links K) (Links K) (ReflectsAt K e f) := by
  have total (x : X) : ∃ y, ReflectsAt K e f x y := by
    rcases lg_rows h ho rot x with z|⟨a,q⟩
    · have silent (u v : X) : Links K x u ↔ Links K x v :=
        ⟨fun k => (z _ k).elim,fun k => (z _ k).elim⟩
      exact ⟨x,fun _ _ _ _ _ _ _ => ⟨silent _ _,silent _ _⟩⟩
    obtain ⟨_,_,p,_⟩ := loc x a q
    exact ⟨_,p⟩
  have forward {x y z w : X} (a : ReflectsAt K e f x y) (b : ReflectsAt K e f z w)
      (xz : Links K x z) : Links K y w := by
    obtain ⟨u,v,p,q,k⟩ := loc x z xz
    exact links_swap ((lg_glue h ho ne rot loc g q b y).mp
      (links_swap ((lg_glue h ho ne rot loc g p a v).mp k)))
  refine ⟨total,?_,fun a b => ⟨forward a b,forward (reflect_symm a) (reflect_symm b)⟩⟩
  intro y
  obtain ⟨_,z⟩ := total y
  exact ⟨_,reflect_symm z⟩

theorem lg_return (g : OrbitEquation K e f o) (axis : AxisOrbit K e o)
    (ho : Origin (Links K) o) (pt : Partner K e t) (et : Links K e t)
    (raw : RawOrient K e) (loc : LocalEdges K e f) : ReturnsAt K e f o := by
  have ne : ¬ Origin (Links K) e := fun z => z t et
  have path : PathEquation K e f o (JointStop K e f o) := g
  have rot := raw.lift path (contact_addresses path et)
  have c := lg_contacts axis ho pt et
  have b := lg_exchange c ho ne rot loc g
  have ef := mark_exchange b
  exact Release.contact_iff.mpr ⟨g,⟨o,e,fun eq => ne (eq ▸ ho)⟩,c,raw,
    _,coupled_reflection b,ef,reflect_symm ef⟩

#print axioms lg_contacts
#print axioms lg_rows
#print axioms lg_glue
#print axioms lg_exchange
#print axioms lg_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
