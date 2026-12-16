import InterReturn
import ReturnOrderField
import PolarScaling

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

variable {p q r s n g : X}

/-- On rows the graph specifies a particular base, unlike the column image. -/
def cq_cube (Q : X → X → Prop) (e o x a : X) :=
  ∃ y, am_mul Q e o x x y ∧ am_mul Q e o x y a

theorem cq_axis (w : rw_marked Q e o f M D P) (p : ro_positive Q e o x) : Aligned Q e x :=
  am_star_axis w (ro_self w p.1)

theorem cq_eval (w : rw_marked Q e o f M D P) (p : ro_positive Q e o x) :
    ∃ a, cq_cube Q e o x a := by
  obtain ⟨s,xs,_⟩ := am_total w (cq_axis w p) x
  obtain ⟨a,xa,_⟩ := am_total w (cq_axis w p) s
  exact ⟨a,s,xs,xa⟩

theorem cq_one : cq_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩

theorem cq_pos (w : rw_marked Q e o f M D P) (px : ro_positive Q e o x)
    (h : cq_cube Q e o x a) : ro_positive Q e o a := by
  obtain ⟨_,xx,xa⟩ := h
  exact ro_times w px (ro_times w px px xx) xa

theorem cq_agree (w : rw_marked Q e o f M D P)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b) (r : SameRow Q x y) :
    SameRow Q a b := by
  obtain ⟨_,xx,xa⟩ := h
  obtain ⟨_,yy,yb⟩ := k
  exact am_congr w xa yb r (am_congr w xx yy r r)

theorem cq_mul_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (pb : ro_positive Q e o b)
    (xy : ro_less Q e o x y) (ab : ro_less Q e o a b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    ro_less Q e o u v := by
  obtain ⟨z,xb,_⟩ := am_total w (cq_axis w px) b
  have rb := cq_axis w pb
  exact ro_trans w ((ro_dilate w px xa xb).mp ab)
    ((ro_dilate w pb (ah_reverse w rb xb) (ah_reverse w rb yb)).mp xy)

theorem cq_strict (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xy : ro_less Q e o x y) : ro_less Q e o a b := by
  obtain ⟨_,xx,xa⟩ := h
  obtain ⟨_,yy,yb⟩ := k
  exact cq_mul_lt w px (ro_times w py py yy) xy (cq_mul_lt w px py xy xy xx yy) xa yb

theorem cq_sqrt (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    ∃ x, ro_positive Q e o x ∧ am_mul Q e o x x a := by
  obtain ⟨x,s,xx,_⟩ := ro_root w pa.1
  exact ⟨x,⟨s,fun r => pa.2 ((am_zero w xx).mpr (.inl r))⟩,xx⟩

theorem cq_equal_squares (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (aa : am_mul Q e o a a c) (bb : am_mul Q e o b b c) : SameRow Q a b := by
  rcases rr_square_split w aa bb with r|s
  · exact r
  exact False.elim (pa.2 (ro_proper w pa.1 pb.1 s).1)

/-- A possibly nonreal cube root of a positive row supplies a positive
    root. Its modulus is the positive square root of the norm. -/
theorem cq_modulus (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    pz_cube Q e o a ↔ ∃ x, ro_positive Q e o x ∧ cq_cube Q e o x a := by
  constructor
  · rintro ⟨z,s,zz,zs⟩
    have rz := ad_axis w zz
    obtain ⟨v,rv,zv,_,_⟩ := am_star_total w rz
    obtain ⟨t,vv,_⟩ := am_total w rv v
    obtain ⟨b,vt,_⟩ := am_total w rv t
    have st := am_anti w zv zv zz vv
    have ab := am_anti w st zv (ah_reverse w (am_closed w zz rz) zs) vt
    have va := am_move w vt am_refl am_refl (am_star_congr w ab (ro_self w pa.1) am_refl)
    obtain ⟨m,zm,_⟩ := am_total w rz v
    have nz : ¬ SameRow Q z o := fun r => pa.2 ((am_zero w zs).mpr (.inl r))
    have nv : ¬ SameRow Q v o := fun r => pa.2 ((am_zero w va).mpr (.inl r))
    have pm : ro_positive Q e o m := ⟨rr_norm w zv zm,aq_live w zm nz nv⟩
    obtain ⟨x,px,xx⟩ := cq_sqrt w pm
    obtain ⟨b,xb,_⟩ := am_total w (cq_axis w px) m
    obtain ⟨p,mm,_⟩ := am_total w (cq_axis w pm) m
    obtain ⟨c,aa,_⟩ := am_total w (cq_axis w pa) a
    obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
    obtain ⟨u,de⟩ := (an_group w).reversible.total d e
    have pz := rpow_succ (rpow_succ (rpow_one w rz) ee zz) de zs
    have pv := rpow_succ (rpow_succ (rpow_one w rv) ee vv) de va
    have pc := (rpow_product w zm pz pv).mpr aa
    have mc := (rpow_step w (rpow_succ (rpow_one w (cq_axis w pm)) ee mm) de).mp pc
    have bb := rr_square_product w xx mm xb mc
    have ba := cq_equal_squares w (ro_times w px pm xb) pa bb aa
    exact ⟨x,px,m,xx,am_move w xb am_refl am_refl ba⟩
  rintro ⟨x,_,hx⟩
  exact ⟨x,hx⟩

#print axioms cq_cube
#print axioms cq_axis
#print axioms cq_eval
#print axioms cq_one
#print axioms cq_pos
#print axioms cq_agree
#print axioms cq_mul_lt
#print axioms cq_strict
#print axioms cq_sqrt
#print axioms cq_equal_squares
#print axioms cq_modulus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
