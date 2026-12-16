import CoordCubes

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

theorem cq_four_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    ro_less Q e o u v ↔ ro_less Q e o x y := by
  constructor
  · intro uv
    rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
    · exact False.elim (ro_strict w uv (am_congr w xa yb r (cq_agree w h k r)))
    · exact lt
    exact False.elim (ro_reverse w uv
      (cq_mul_lt w py (cq_pos w px h) gt (cq_strict w py px k h gt) yb xa))
  exact fun xy => cq_mul_lt w px (cq_pos w py k) xy (cq_strict w px py h k xy) xa yb

/-- The fourth root y of x d is obtained by two positive square roots.
    It cannot cross the desired cube root, even when that root is absent. -/
theorem cq_step (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x)
    (h : cq_cube Q e o x a) :
    ∃ y b, ro_positive Q e o y ∧ cq_cube Q e o y b ∧
      (ro_less Q e o a d → ro_less Q e o x y ∧ ro_less Q e o b d) ∧
      (ro_less Q e o d a → ro_less Q e o y x ∧ ro_less Q e o d b) := by
  obtain ⟨v,xd,_⟩ := am_total w (cq_axis w px) d
  obtain ⟨t,pt,tt⟩ := cq_sqrt w (ro_times w px pd xd)
  obtain ⟨y,py,yy⟩ := cq_sqrt w pt
  obtain ⟨b,yt,_⟩ := am_total w (cq_axis w py) t
  obtain ⟨z,yb,_⟩ := am_total w (cq_axis w py) b
  have k : cq_cube Q e o y b := ⟨t,yy,yt⟩
  have yv := am_move w yb am_refl am_refl (am_rev (am_assoc w yy yt tt yb))
  obtain ⟨u,xa,_⟩ := am_total w (cq_axis w px) a
  obtain ⟨r,yd,_⟩ := am_total w (cq_axis w py) d
  have dx := ah_reverse w (cq_axis w pd) xd
  have dy := ah_reverse w (cq_axis w pd) yd
  refine ⟨y,b,py,k,?_,?_⟩
  · intro ad
    have xy := (cq_four_lt w px py h k xa yv).mp ((ro_dilate w px xa xd).mp ad)
    exact ⟨xy,(ro_dilate w py yv yd).mpr ((ro_dilate w pd dx dy).mp xy)⟩
  intro da
  have yx := (cq_four_lt w py px k h yv xa).mp ((ro_dilate w px xd xa).mp da)
  exact ⟨yx,(ro_dilate w py yd yv).mpr ((ro_dilate w pd dy dx).mp yx)⟩

/-- If x is above one then its cube is above x. Below one the order reverses. -/
theorem cq_grow (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (h : cq_cube Q e o x a) :
    (ro_less Q e o e x → ro_less Q e o x a) ∧
    (ro_less Q e o x e → ro_less Q e o a x) := by
  obtain ⟨t,xx,xt⟩ := h
  have xe := am_one_right w (cq_axis w px)
  constructor
  · exact fun ex => (ro_dilate w px xe xt).mp (ro_trans w ex ((ro_dilate w px xe xx).mp ex))
  exact fun hx => (ro_dilate w px xt xe).mp (ro_trans w ((ro_dilate w px xx xe).mp hx) hx)

#print axioms cq_four_lt
#print axioms cq_step
#print axioms cq_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
