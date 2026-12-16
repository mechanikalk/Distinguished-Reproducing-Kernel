import RowAreaBase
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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-- If the initial point and its translate give the same reading along
    a live direction, the displacement is silent there. -/
theorem rsp_offset (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (s : Same Q k x u) (d : IntrinsicSum Q x b u) : sx_quiet Q k b := by
  have plus := (an_group w).reversible
  have z := ra_origin w
  have quiet := plus.back nk (plus.zero z x).2 d s
  exact fun t rt h => z t ((quiet t rt).mpr h)

/-- A scalar action takes a silent input to a silent output. For a
    nonzero action, use the reverse partner on each test point. -/
theorem rsp_quiet (w : rw_marked Q e o f M D P) (q : sx_quiet Q k y)
    (m : am_mul Q e o a y b) : sx_quiet Q k b := by
  intro t rt bt
  rcases m with ⟨_,bo⟩|⟨H,J,p,_,yb⟩
  · exact ra_origin w t ((bo t).mp bt)
  have pair := am_exact w p
  obtain ⟨i,it⟩ := pair.2.1.2.1 t
  obtain ⟨v,rv,vi⟩ := (pair.2.1.2.2 it k).mpr (rw_align rt)
  exact q v rv ((rw_column w.1 vi).mpr ((pair.2.2 yb it).mpr bt))

/-- A given displacement in an elementary step is a scalar multiple of
    its stationary argument. A live perpendicular direction suffices
    when the stationary argument and displacement are both live. -/
theorem rsp_displacement (w : rw_marked Q e o f M D P)
    (s : ev_step Q x y u) (d : IntrinsicSum Q x b u) : ∃ a, am_mul Q e o a y b := by
  have z := ra_origin w
  have zero (bo : SameRow Q b o) : ∃ a, am_mul Q e o a y b :=
    ⟨o,.inl ⟨am_refl,bo⟩⟩
  rcases ag_classify w y with hy|⟨i,yi⟩
  · have xu : SameRow Q x u :=
      fun k => s k (fun t _ => hy t) k (.inl rfl)
    exact zero ((an_group w).cancel d (((an_group w).reversible.zero z x).2) (am_rev xu))
  rcases ag_classify w b with hb|⟨j,bj⟩
  · exact zero (fun t => ⟨fun h => (hb t h).elim,fun h => (z t h).elim⟩)
  have ny : ¬ Origin Q y := fun h => h i yi
  obtain ⟨k,nk,ky⟩ := rsl_perp w y
  have kb := rsp_offset w nk (s k ky) d
  obtain ⟨H,J,p,yb⟩ := af_orbit w ny (fun h => h j bj) (af_shorten w ny nk ky kb)
  obtain ⟨a,ea⟩ := p.1.1 e
  exact ⟨a,am_of p ea yb⟩

theorem rsp_observe (w : rw_marked Q e o f M D P)
    (m : am_mul Q e o a y b) (d : IntrinsicSum Q x b u) : ev_step Q x y u := by
  intro k q
  have kb := rsp_quiet w q m
  have plus := (an_group w).reversible
  rcases ag_classify w k with hk|⟨i,ki⟩
  · have hb : Origin Q b := fun t => kb t (.inr (fun ⟨v,kv,_⟩ => hk v kv))
    have xu := (an_group w).single (plus.zero hb x).2 d
    exact fun t _ => xu t
  have z := ra_origin w
  have low : Same Q k o b := fun t rt =>
    ⟨fun h => (z t h).elim,fun h => (kb t rt h).elim⟩
  exact plus.compatible (fun h => h i ki) (fun _ _ => Iff.rfl) low (plus.zero z x).2 d

/-- The original contact test for an elementary change of a pair is
    exactly a shear of the first point along the second, on rows. -/
theorem rsp_iff (w : rw_marked Q e o f M D P) :
    ev_step Q x y u ↔ ∃ a b, am_mul Q e o a y b ∧ IntrinsicSum Q x b u := by
  constructor
  · intro s
    obtain ⟨b,d⟩ := (an_group w).reversible.onto x u
    obtain ⟨a,m⟩ := rsp_displacement w s d
    exact ⟨a,b,m,d⟩
  rintro ⟨a,b,m,d⟩
  exact rsp_observe w m d

#print axioms rsp_offset
#print axioms rsp_quiet
#print axioms rsp_displacement
#print axioms rsp_observe
#print axioms rsp_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
