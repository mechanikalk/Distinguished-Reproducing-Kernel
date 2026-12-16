import ReturnExposureBase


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

/-- The axial projection follows from the contact decision and axial symmetry. -/
theorem ev_project (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e x a := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have m := sc_step sym zero sh (sc_position s turn) axes
  have nz := (s.origin _).mp zero
  obtain ⟨t,rt,et⟩ := (test e).resolve_right
    (fun z => (sx_reverse sym zero m z ne).2 ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  rcases test x with ⟨v,rv,xv⟩|silent
  · have pt := sc_at nz axes (fun h => ne ((s.origin _).mpr h))
      ((aligned_change s e e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
    have reach {k w : X} (rk : Radial Q e k) (wk : Q w k) : Partner (sx_edges Q e o) e k :=
      sc_at nz axes (fun h => (s.origin _).mpr h _ (sym _ _ wk))
        ((aligned_change s e k).mp ⟨k,rk,fun _ => Iff.rfl⟩)
    obtain ⟨U,V,h,tv⟩ := pair_then (pair_back (reach rt et)) (reach rv xv)
    obtain ⟨a,ea⟩ := h.2.1.1 e
    have av := links_swap ((h.link tv ea).mp (links_swap ((s _ _).mp et)))
    have same := sx_same_contact nz axes ((s.radial _ _).mp rv) ((s _ _).mp xv) av
    exact ⟨a,(s.radial _ _).mpr (axes.2 e a pt ⟨_,_,h.swap,ea⟩),
      fun w rw => (s _ _).trans ((same w ((s.radial _ _).mp rw)).trans (s _ _).symm)⟩
  exact ⟨o,zero_axis zero,fun w rw =>
    ⟨fun h => (silent _ rw h).elim,fun h => (zero _ h).elim⟩⟩

/-- Pull a point back by a translation to its axial projection.
    The residual has no contact on the reference direction. -/
theorem ev_residual (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a b P, Radial Q e a ∧ sx_quiet Q e b ∧ Generation.Parallel Q P ∧ P o a ∧ P b x := by
  obtain ⟨a,ra,xa⟩ := ev_project g ax x
  obtain ⟨sym,_,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  obtain ⟨_,_,_,_,_,_,move⟩ := sh
  obtain ⟨P,_,p,oa,_⟩ := move a
  obtain ⟨b,bx⟩ := p.onto x
  have bo := (p.compare ne bx oa).mpr xa
  exact ⟨a,b,P,ra,fun t rt hit => zero t ((bo t rt).mp hit),p,oa,bx⟩

theorem ev_off (g : sc_base Q e o) (ax : pj_axis Q e o) (nx : ¬ Aligned Q e x) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨a,b,P,ra,q,p,oa,bx⟩ := ev_residual g ax x
  refine ⟨b,?_,q⟩
  intro z
  exact nx ⟨a,ra,dc_parallel_row g.1 p oa bx
    (fun t => ⟨fun h => (g.2.2.1 _ h).elim,fun h => (z _ h).elim⟩)⟩

#print axioms ev_project
#print axioms ev_residual
#print axioms ev_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
