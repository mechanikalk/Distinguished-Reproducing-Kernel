import ReturnForcedExchange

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


variable {P R U V A B C T W : X → X → Prop}


theorem fj_access (g : fj_base Q e o M) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y := by
  have z := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z ne
  obtain ⟨U,V,m,xy⟩ := sc_orbit ((s.origin o).mp z) (gr_axes g.1 z ne (fj_local_axis g))
    (gr_orient s g.2.2.2.1) (fun h => nx ((s.origin _).mpr h))
    (fun h => ny ((s.origin _).mpr h)) ((aligned_change s _ _).mp al)
  exact ⟨U,V,sc_pair_of s m,xy⟩

theorem fj_resolve (g : fj_base Q e o M) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  have z := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z ne
  have test (u : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) u t) ∨ sx_quiet (Links (sx_edges Q e o)) e u :=
    (ex_decide g.1 g.2.1 (fj_local_axis g).1 u).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  have t := tr_test ((s.origin _).mp z) (fun h => ne ((s.origin _).mpr h))
    (gr_axes g.1 z ne (fj_local_axis g)) (gr_orient s g.2.2.2.1) test
    (fun h => nk ((s.origin _).mpr h)) x
  exact t.imp (fun ⟨a,r,xa⟩ => ⟨a,(s.radial _ _).mpr r,(s _ _).mpr xa⟩)
    (sc_transfer s).mpr

theorem fj_perp (g : fj_base Q e o M) (x : X) : ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  have z := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z ne
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  obtain ⟨k,nk,kx⟩ := tr_perp ((s.origin _).mp z) (fun h => ne ((s.origin _).mpr h))
    (gr_axes g.1 z ne (fj_local_axis g)) (gr_orient s g.2.2.2.1)
    (fun h => nf ((s.origin _).mpr h)) ((sc_transfer s).mp ef) x
  exact ⟨k,fun h => nk ((s.origin _).mp h),(sc_transfer s).mpr kx⟩

/-- A direction is exactly the zero projection on its perpendicular. -/
theorem fj_ray (g : fj_base Q e o M) (na : ¬ Origin Q a) (nk : ¬ Origin Q k)
    (ka : sx_quiet Q k a) (x : X) : Aligned Q a x ↔ Same Q k o x := by
  have z := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z ne
  constructor
  · intro h
    rcases (fj_classify g x).2 with rfl|⟨b,xb⟩
    · exact ident
    obtain ⟨_,_,p,ax⟩ := fj_access g na (fun t => t b xb) h
    obtain ⟨m,oo⟩ := fj_pair g p
    exact (m.compare nk oo ax).mp (fun t rt =>
      ⟨fun u => (z t u).elim,fun u => (ka t rt u).elim⟩)
  intro h
  have kx : sx_quiet Q k x := fun t rt hit => z _ ((h t rt).mpr hit)
  exact (aligned_change s _ _).mpr
    (tr_local ((s.origin _).mp z) (fun u => ne ((s.origin _).mpr u))
      (gr_axes g.1 z ne (fj_local_axis g)) (gr_orient s g.2.2.2.1)
      (tr_layers s (fj_local_axis g).1) (fun u => fj_not_quiet g ((sc_transfer s).mpr u))
      (fun u => na ((s.origin _).mpr u)) (fun u => nk ((s.origin _).mpr u))
      ((sc_transfer s).mp (fj_reverse g na ka)) ((sc_transfer s).mp kx))

theorem fj_add_ray (g : fj_base Q e o M) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) (ay : Aligned Q a y) (sum : IntrinsicSum Q x y z) : Aligned Q a z := by
  obtain ⟨k,nk,ka⟩ := fj_perp g a
  have h := fj_ray g na nk ka
  have p := (fj_addition g).reversible
  exact (h z).mpr (p.compatible nk ((h x).mp ax) ((h y).mp ay)
    (p.zero (fj_origin g).1 o).1 sum)

/-- Lift the projection at y to any ray whose base point meets y. -/
theorem fj_lift (g : fj_base Q e o M) (ay : Q a y) (x : X) :
    ∃ b, Aligned Q a b ∧ Same Q y x b := by
  have ny : ¬ Origin Q y := fun h => h a (g.1 _ _ ay)
  rcases fj_resolve g ny x with ⟨t,r,xt⟩|q
  · have nt : ¬ Origin Q t := fun h => h _ (g.1 _ _ xt)
    obtain ⟨U,V,p,yt⟩ := fj_access g ny nt ⟨t,r,fun _ => Iff.rfl⟩
    obtain ⟨b,ab⟩ := p.2.1.1 a
    exact ⟨b,p.2.1.aligned ab,(fj_four_change g ny nt (p.1.aligned yt) x b).mp
      (rb_shift_meet g.1 xt (((sc_swap g.1 p).2.2 ab yt).mp ay))⟩
  exact ⟨o,⟨o,zero_axis (fj_origin g).1,fun _ => Iff.rfl⟩,fun t rt =>
    ⟨fun h => (q t rt h).elim,fun h => ((fj_origin g).1 t h).elim⟩⟩

#print axioms fj_access
#print axioms fj_resolve
#print axioms fj_perp
#print axioms fj_ray
#print axioms fj_add_ray
#print axioms fj_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
