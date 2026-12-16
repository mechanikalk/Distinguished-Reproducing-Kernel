import ReturnArithmeticRotate
import ReturnArithmeticVertical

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
/-- Test a proposed pairing value by all scalar rescalings of the
    second point. The only observation is the original contact relation. -/
def ap_value (Q : X → X → Prop) (e o x y a : X) :=
  Aligned Q e a ∧ ∀ {t b}, am_mul Q e o t y b → (Q x b ↔ Q a t)

theorem ap_sep (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (s : Same Q e a b) : SameRow Q a b := by
  have qa := (rs_line w (ra_origin w) _).mpr ra
  have qb := (rs_line w (ra_origin w) _).mpr rb
  exact av_separate w s (fun t r => ⟨fun h => (qa t r h).elim,fun h => (qb t r h).elim⟩)

theorem ap_unique (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (k : ap_value Q e o x y b) : SameRow Q a b := by
  apply ap_sep w h.1 k.1
  intro t rt
  obtain ⟨_,p,_⟩ := am_total w (rw_align rt) y
  exact (h.2 p).symm.trans (k.2 p)

theorem ap_compat (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (ab : SameRow Q a b) :
    ap_value Q e o u v b := by
  refine ⟨am_along h.1 ab,?_⟩
  intro t s ts
  exact (xu s).symm.trans ((h.2 (am_move w ts am_refl (am_rev yv) am_refl)).trans (ab t))

theorem ap_zero (w : rw_marked Q e o f M D P) (x : X) : ap_value Q e o o x o :=
  ⟨am_null w,fun {_ _} _ => ⟨fun h => (ra_origin w _ h).elim,fun h => (ra_origin w _ h).elim⟩⟩

theorem ap_null (w : rw_marked Q e o f M D P) (oy : Origin Q y) (x : X) :
    ap_value Q e o x y o := by
  refine ⟨am_null w,?_⟩
  intro t u m
  have z := (am_is_zero w).mpr ((am_zero w m).mpr (.inr ((am_is_zero w).mp oy)))
  exact ⟨fun h => (z x (w.1 _ _ h)).elim,fun h => (ra_origin w _ h).elim⟩

theorem ap_equal (w : rw_marked Q e o f M D P) (ny : ¬ Origin Q y)
    (h : ap_value Q e o x y a) (k : ap_value Q e o z y a) : Same Q y x z := by
  intro t rt
  rcases ag_classify w t with zo|⟨u,tu⟩
  · exact ⟨fun v => (zo _ (w.1 _ _ v)).elim,fun v => (zo _ (w.1 _ _ v)).elim⟩
  obtain ⟨H,J,p,yt⟩ := af_orbit w ny (fun o => o _ tu) (rw_align rt)
  obtain ⟨b,eb⟩ := p.1.1 e
  have m : am_mul Q e o b y t := am_of p eb yt
  exact (h.2 m).trans (k.2 m).symm

theorem ap_change (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (s : Same Q y z x) : ap_value Q e o z y a := by
  refine ⟨h.1,?_⟩
  intro t u m
  have ru : Aligned Q y u := by
    rcases m with ⟨_,uo⟩|⟨_,_,p,_,yu⟩
    · exact am_along (rw_align (zero_axis (ra_origin w))) (am_rev uo)
    exact p.1.aligned yu
  exact (av_test w s ru).trans (h.2 m)

theorem ap_linear (w : rw_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (bx : am_mul Q e o b x z) (ba : am_mul Q e o b a c) : ap_value Q e o z y c := by
  refine ⟨am_closed w ba h.1,?_⟩
  intro t u ty
  obtain ⟨d,rd,bd,_⟩ := am_star_total w (ad_axis w ba)
  obtain ⟨r,du,_⟩ := am_total w rd u
  obtain ⟨s,dt,_⟩ := am_total w rd t
  exact (am_adjoint w bd bx du).trans
    ((h.2 (am_compose w dt ty du)).trans (am_adjoint w bd ba dt).symm)

#print axioms ap_value
#print axioms ap_sep
#print axioms ap_unique
#print axioms ap_compat
#print axioms ap_zero
#print axioms ap_null
#print axioms ap_equal
#print axioms ap_change
#print axioms ap_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
