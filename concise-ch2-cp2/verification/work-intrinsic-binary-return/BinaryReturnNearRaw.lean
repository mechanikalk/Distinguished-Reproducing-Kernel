import BinaryReturnBase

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

local notation "L" => Links K
variable {U V : X → X → Prop}

/-- A slide from the origin suffices for silence on the other axis. -/
theorem bn_cross (ho : Origin L o) (g : br_base K e f o)
    (ay : Aligned L f y) (px : Partner K e x) : ¬ Links K y x := by
  obtain ⟨_,sl,oe⟩ := g.2.2
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨v,vy⟩ := m.2.1.2.1 y
  have av := (m.2.1.2.2 vy f).mpr ay
  exact fun yx => ho v ((total_on_line (sl.along oe) av).mpr
    ((m.link ex vy).mpr (links_swap yx)))

theorem bn_live (ho : Origin L o) (g : br_base K e f o)
    (et : Links K e t) : ¬ Origin L f := by
  obtain ⟨_,m,oe⟩ := g.2.2
  exact fun no => ho t ((m.along oe t (.inr (fun ⟨z,h,_⟩ => no z h))).mpr et)

theorem bn_zero (ho : Origin L o) (cov : AxisCover K e o)
    (g : br_base K e f o) (a : Aligned L f x) : Same L e o x := by
  intro t rt
  refine ⟨fun h => (ho _ h).elim,?_⟩
  intro xt
  exact (bn_cross ho g a ((cov t ⟨_,rt,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho x (eq ▸ links_swap xt))) xt).elim

theorem bn_row (g : br_base K e f o) (row : SameRow L x y) :
    Partner K x y := by
  have m : LineMotion L (SameRow L) := by
    refine ⟨fun _ => ⟨_,fun _ => Iff.rfl⟩,fun _ => ⟨_,fun _ => Iff.rfl⟩,?_⟩
    intro u v h k
    exact ⟨fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t)⟩,
      fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t).symm⟩⟩
  have read := g.2.1 (SameRow L)
    ⟨m.1,m.2.1,fun a b _ _ l => rl_probes (total_probe_rows links_swap a b) l⟩
  exact ⟨_,_,⟨m,m,fun h a z => ⟨read.2.2 h a z,read.2.2 a h z⟩⟩,row⟩

theorem bn_probe (g : br_base K e f o)
    (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t := by
  obtain ⟨t,p⟩ := g.1 x
  have et := links_swap ((lr_read ho cov p e (.inl rfl)).mp (links_swap ex))
  exact ⟨t,(cov t ⟨_,p.1,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho e (eq ▸ links_swap et)),et⟩

theorem bn_decide (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (et : Links K e t) (pt : Partner K e t)
    (au : Aligned L e u) (read : on_read K x f u v) :
    (∃ z, Partner K f z ∧ Links K x z) ∨
    (∀ M N, LinkedPair K M N → ¬ ProbeHit L M x f) := by
  rcases cov u au with eq|pu
  · subst u
    exact .inr (fun M N m hit => ((read _ _ m).mp hit).elim (fun _ h => ho _ h.2))
  rcases lr_touch ho cov et pt (g.1 v) with ⟨w,pw,vw⟩|vo
  · obtain ⟨M,N,m,uw⟩ := pair_then (pair_back pu) pw
    obtain ⟨j,vj⟩ := m.2.1.2.1 v
    have probe : ProbeHit L (Reverse N) x f :=
      (read _ _ (linked_reverse m.swap)).mpr ⟨j,vj,(m.link uw vj).mpr (links_swap vw)⟩
    obtain ⟨z,fz,xz⟩ := probe
    exact .inl ⟨z,⟨_,_,linked_reverse m.swap,fz⟩,xz⟩
  right
  intro M N m hit
  obtain ⟨z,vz,uz⟩ := (read _ _ m).mp hit
  obtain ⟨w,wu⟩ := m.2.1.2.1 u
  have aw := (m.2.1.2.2 wu e).mpr au
  exact ho w ((total_on_line vo aw).mp ((m.link vz wu).mpr (links_swap uz)))

theorem bn_pivot_tilt (g : br_base K e f o)
    (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : rn_tilt K e f := by
  intro x ex
  obtain ⟨t,pt,et⟩ := bn_probe g ho cov ex
  obtain ⟨a,b,p⟩ := test x ex
  obtain ⟨u,v,_,_,read,ax⟩ := (p x (.inl ex)).2 f (.inr rfl)
  rcases bn_decide g ho cov et pt (ax rfl) read with hit|quiet
  · exact .inr hit
  obtain ⟨z,zt,unq⟩ := (p t (.inl et)).1
  have eq : x=t := by
    apply unq pt.aligned x ex
    constructor
    · intro M N m
      obtain ⟨j,ej⟩ := m.1.1 e
      have same := total_on_line (rn_lock (pair_self K e) (links_swap et) (links_swap ex))
        (m.1.aligned ej)
      exact (zt.1 M N m).trans ((m.probe_row ej (fun _ => Iff.rfl)).trans
        (same.trans (m.probe_row ej (fun _ => Iff.rfl)).symm))
    intro M N m
    apply (zt.2 M N m).trans
    refine ⟨?_,fun hit => (quiet M N m hit).elim⟩
    rintro ⟨j,fj,tj⟩
    exact (bn_cross ho g (m.1.aligned fj) pt (links_swap tj)).elim
  exact .inl (eq.symm ▸ pt.aligned)

#print axioms bn_cross
#print axioms bn_live
#print axioms bn_zero
#print axioms bn_row
#print axioms bn_probe
#print axioms bn_decide
#print axioms bn_pivot_tilt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

