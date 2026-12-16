import RowAreaResults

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

variable {p q r s n : X}

/-- The affine chart of the homogeneous change (x,d) ↦ (x,d+h(x,y)).
    Only points with a finite representative have an image. -/
def ta_chart (Q : X → X → Prop) (e o y x u : X) :=
  ∃ a q, ap_value Q e o x y a ∧ IntrinsicSum Q e a q ∧ am_mul Q e o q u x

theorem ta_normal (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a)
    (ea : IntrinsicSum Q e a q) : ta_chart Q e o y x u ↔ am_mul Q e o q u x := by
  refine ⟨?_,fun m => ⟨a,q,xy,ea,m⟩⟩
  rintro ⟨b,r,h,s,m⟩
  have rq := (an_group w).single ((ag_rows w am_refl (ap_unique w h xy) am_refl).mp s) ea
  exact am_move w m rq am_refl am_refl

theorem ta_change (w : rw_marked Q e o f M D P) (h : ta_chart Q e o y x u)
    (yb : SameRow Q y b) (xa : SameRow Q x a) (uc : SameRow Q u c) :
    ta_chart Q e o b a c := by
  obtain ⟨i,q,p,s,m⟩ := h
  exact ⟨i,q,ap_compat w p xa yb am_refl,s,am_move w m am_refl uc xa⟩

theorem ta_no_pole (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a)
    (pole : IntrinsicSum Q e a o) : ¬ ta_chart Q e o y x u := by
  intro h
  have xo := (am_zero w ((ta_normal w xy pole).mp h)).mpr (.inl am_refl)
  exact (an_axis w pole).2 (ap_unique w (ap_compat w xy xo am_refl am_refl) (ap_zero w y))

theorem ta_live (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a)
    (ea : IntrinsicSum Q e a q) (h : ta_chart Q e o y x u) : ¬ SameRow Q q o :=
  fun qo => ta_no_pole w xy ((ag_rows w am_refl am_refl qo).mp ea) h

theorem ta_unique (w : rw_marked Q e o f M D P) (h : ta_chart Q e o y x u)
    (k : ta_chart Q e o y x v) : SameRow Q u v := by
  obtain ⟨a,q,xy,ea,m⟩ := h
  exact (am_cancel w (ta_live w xy ea k) m ((ta_normal w xy ea).mp k)).mpr am_refl

theorem ta_regular (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a)
    (reg : ¬ IntrinsicSum Q e a o) :
    ∃ u, ta_chart Q e o y x u ∧ ∀ v, ta_chart Q e o y x v → SameRow Q v u := by
  obtain ⟨q,rq,s,_⟩ := ah_sum w am_unit xy.1
  have nq : ¬ SameRow Q q o := fun qo => reg ((ag_rows w am_refl am_refl qo).mp s)
  obtain ⟨r,rr,_,_,qr,_,_,_⟩ := am_inverse w rq nq
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨t,qu,_⟩ := am_total w rq u
  have tx := am_congr w (am_compose w qr rx qu) am_one_left am_refl am_refl
  have h : ta_chart Q e o y x u := ⟨a,q,xy,s,am_move w qu am_refl am_refl tx⟩
  exact ⟨u,h,fun _ k => ta_unique w k h⟩

theorem ta_domain (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a) :
    (∃ u, ta_chart Q e o y x u) ↔ ¬ IntrinsicSum Q e a o := by
  constructor
  · rintro ⟨u,h⟩ p
    exact ta_no_pole w xy p h
  intro r
  obtain ⟨u,h,_⟩ := ta_regular w xy r
  exact ⟨u,h⟩

theorem ta_zero (w : rw_marked Q e o f M D P) :
    ta_chart Q e o o x u ↔ SameRow Q u x := by
  have g := an_group w
  refine (ta_normal w (ap_null w g.origin x) (g.reversible.zero g.origin e).2).trans
    ⟨fun h => am_congr w am_one_left h am_refl am_refl,?_⟩
  exact fun h => am_move w am_one_left am_refl am_refl h

/-- Denominators multiply exactly along successive changes. The second
    and combined denominators may both vanish. -/
theorem ta_factor (w : rw_marked Q e o f M D P)
    (yt : IntrinsicSum Q y t z) (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (qu : am_mul Q e o q u x) (ut : ap_value Q e o u t b) (eb : IntrinsicSum Q e b r)
    (xz : ap_value Q e o x z c) (ec : IntrinsicSum Q e c s) : am_mul Q e o q r s := by
  have rq := ad_axis w qu
  obtain ⟨d,qb,_⟩ := am_total w rq b
  obtain ⟨j,ad⟩ := (an_group w).reversible.total a d
  obtain ⟨i,qr,_⟩ := am_total w rq r
  have ej := az_rotate w ea ad (ag_distrib w eb (am_one_right w rq) qb qr)
  have jc := ap_unique w (ah_add_right w xy (ap_linear w ut qu qb) yt ad) xz
  have is' := (an_group w).single ((ag_rows w am_refl jc am_refl).mp ej) ec
  exact am_move w qr am_refl am_refl is'

/-- The intermediate point must exist in the affine chart. Once that
    condition is met, the final domains and outputs agree exactly. -/
theorem ta_compose (w : rw_marked Q e o f M D P) (yt : IntrinsicSum Q y t z)
    (xu : ta_chart Q e o y x u) : ta_chart Q e o t u v ↔ ta_chart Q e o z x v := by
  obtain ⟨a,q,xy,ea,qu⟩ := xu
  obtain ⟨b,ut,_⟩ := ap_total w u t
  obtain ⟨r,rr,eb,_⟩ := ah_sum w am_unit ut.1
  obtain ⟨c,xz,_⟩ := ap_total w x z
  obtain ⟨s,_,ec,_⟩ := ah_sum w am_unit xz.1
  have qr := ta_factor w yt xy ea qu ut eb xz ec
  refine (ta_normal w ut eb).trans (Iff.trans ?_ (ta_normal w xz ec).symm)
  refine ⟨fun rv => am_compose w qr rv qu,?_⟩
  intro sv
  obtain ⟨j,rv,_⟩ := am_total w rr v
  obtain ⟨i,qj,_⟩ := am_total w (ad_axis w qu) j
  have ix := am_congr w (am_compose w qr rv qj) sv am_refl am_refl
  have nq := ta_live w xy ea (show ta_chart Q e o y x u from ⟨a,q,xy,ea,qu⟩)
  exact am_move w rv am_refl am_refl ((am_cancel w nq qj qu).mpr ix)

theorem ta_inverse (w : rw_marked Q e o f M D P) (yt : IntrinsicSum Q y t o) :
    ta_chart Q e o y x u ↔ ta_chart Q e o t u x :=
  ⟨fun xu => (ta_compose w yt xu).mpr ((ta_zero w).mpr am_refl),
   fun ux => (ta_compose w (an_swap w yt) ux).mpr ((ta_zero w).mpr am_refl)⟩

theorem ta_range (w : rw_marked Q e o f M D P) (yt : IntrinsicSum Q y t o)
    (ut : ap_value Q e o u t a) :
    (∃ x, ta_chart Q e o y x u) ↔ ¬ IntrinsicSum Q e a o := by
  refine (Iff.trans ?_ (ta_domain w ut))
  exact ⟨fun ⟨x,h⟩ => ⟨x,(ta_inverse w yt).mp h⟩,fun ⟨x,h⟩ => ⟨x,(ta_inverse w yt).mpr h⟩⟩

theorem ta_graph (w : rw_marked Q e o f M D P) (yt : IntrinsicSum Q y t z)
    (xy : ap_value Q e o x y a) :
    (∃ u, ta_chart Q e o y x u ∧ ta_chart Q e o t u v) ↔
      ¬ IntrinsicSum Q e a o ∧ ta_chart Q e o z x v := by
  constructor
  · rintro ⟨u,p,h⟩
    exact ⟨(ta_domain w xy).mp ⟨u,p⟩,(ta_compose w yt p).mp h⟩
  rintro ⟨reg,k⟩
  obtain ⟨u,p⟩ := (ta_domain w xy).mpr reg
  exact ⟨u,p,(ta_compose w yt p).mpr k⟩

#print axioms ta_chart
#print axioms ta_normal
#print axioms ta_change
#print axioms ta_no_pole
#print axioms ta_live
#print axioms ta_unique
#print axioms ta_regular
#print axioms ta_domain
#print axioms ta_zero
#print axioms ta_factor
#print axioms ta_compose
#print axioms ta_inverse
#print axioms ta_range
#print axioms ta_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
