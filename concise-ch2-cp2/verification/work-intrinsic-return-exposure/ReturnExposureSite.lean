import ReturnExposureScale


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

/-- The ambient motion requirements, with alignment by actual probe
    symmetries. There is no transverse mark. -/
def ev_site (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x) ∧ pj_axis Q e o

theorem ev_site_of (st : Start Q e f o) : ev_site Q e o := by
  obtain ⟨sym,thin,zero,_,turn,test⟩ := sx_env_of st
  exact ⟨sym,thin,zero,sc_shift_of st,turn,test,pj_axis_of st⟩

theorem ev_base (g : ev_site Q e o) : sc_base Q e o ∧ pj_axis Q e o := by
  obtain ⟨sym,thin,zero,sh,turn,test,ax⟩ := g
  refine ⟨⟨sym,thin,zero,sh,?_,test⟩,ax⟩
  intro x
  obtain ⟨y,_,d,xy,h⟩ := turn x
  exact ⟨y,_,sc_turn_of sym (sx_graph sym zero (sc_live sym sh)) d,xy,h⟩

theorem ev_inverse_pull (m : ProbeSymmetry Q M) : ev_pull Q (fun x y => M y x) := by
  refine ⟨m.2.1,?_⟩
  intro k
  obtain ⟨j,kj⟩ := m.1 k
  exact ⟨j,fun xl _ d => (m.2.2 xl kj _ d).symm⟩

/-- The same change can be reproduced either on one slot or by
    identical changes on both slots, according to the test. -/
def ev_single (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∃ D, Dilation Q D ∧ ev_effect Q M D Eq

def ev_shared (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∃ D, Dilation Q D ∧ ev_effect Q M D D

/-- A turn need only permit each pair to be observed with the
    first input on its turned axis. -/
def ev_focus (Q : X → X → Prop) :=
  ∀ M, ProbeSymmetry Q M → ∀ x y u v, M x u → M y v →
    ∃ r t, Radial Q u r ∧ ev_link Q x y r t

theorem ev_single_focus (h : ev_single Q) : ev_focus Q := by
  intro M m x y a b xa yb
  obtain ⟨_,d,v⟩ := h _ (ev_inverse_pull m)
  obtain ⟨_,da⟩ := d.total a
  exact ⟨_,_,d.ray da,v xa yb da rfl⟩

/-- Only the inverse of a turn is used here. In particular we need
    no bound on fixed directions, commutation or count of dimensions. -/
theorem ev_silent_pair (site : ev_site Q e o) (h : ev_focus Q)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y := by
  obtain ⟨g,ax⟩ := ev_base site
  have s := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  obtain ⟨a,M,m,xa,al⟩ := site.2.2.2.2.1 x
  obtain ⟨b,yb⟩ := m.1 y
  rcases (pj_axes g ax).1 _ ((aligned_change s _ _).mp al) with eq|⟨_,_,pair,ea⟩
  · have no : Origin Q a := eq.symm ▸ g.2.2.1
    exact total_aligned_flip ⟨_,zero_axis (((probe_bridge m).origin xa).mpr no),fun _ => Iff.rfl⟩
  have read {r t} (ar : Radial Q a r) (link : ev_link Q x y r t) : Aligned Q x y := by
    have er := (aligned_change s _ _).mpr (total_on_axis pair ea
      ((aligned_change s _ _).mp (show Aligned Q a r from ⟨_,ar,fun _ => Iff.rfl⟩)))
    refine ev_reverse link _ (ev_quiet_test g ax) ?_ qx qy
    intro qr _
    have z : Origin Q r := fun k hit =>
      (sx_reverse g.1 g.2.2.1
        (sc_step g.1 g.2.2.1 g.2.2.2.1 (sc_position s g.2.2.2.2.1) (pj_axes g ax))
        qr (fun no => no k hit)).2 er
    exact total_aligned_flip ⟨_,zero_axis z,fun _ => Iff.rfl⟩
  obtain ⟨_,_,r,w⟩ := h M m x y a b xa yb
  exact read r w

theorem ev_recover (site : ev_site Q e o) (pin : ev_unit Q e)
    (h : ev_focus Q) : ev_input Q e o := by
  obtain ⟨g,ax⟩ := ev_base site
  obtain ⟨_,off⟩ := ev_outside g ax pin
  obtain ⟨f,nf,ef⟩ := ev_off g ax off
  have reach : sx_reach Q e f := fun x =>
    (g.2.2.2.2.2 x).imp id (fun q => ev_silent_pair site h ef q)
  have s := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  have rot := sc_position s g.2.2.2.2.1
  have axes := pj_axes g ax
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step g.1 g.2.2.1 g.2.2.2.1 rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨_,p,_⟩ := sc_spine g.1 g.2.2.1 g.2.1 s axes rot sl oe ao ae reach
  exact ⟨g,ax,ev_cover_of p,pin⟩

#print axioms ev_site
#print axioms ev_site_of
#print axioms ev_base
#print axioms ev_inverse_pull
#print axioms ev_single
#print axioms ev_shared
#print axioms ev_focus
#print axioms ev_single_focus
#print axioms ev_silent_pair
#print axioms ev_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
