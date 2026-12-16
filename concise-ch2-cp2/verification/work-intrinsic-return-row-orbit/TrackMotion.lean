import TrackInput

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

/-- Two positive square roots suffice to take a step. -/
theorem trm_next (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (px : ro_positive Q e o x) :
    ∃ y, trq_move Q e o d x y := by
  obtain ⟨v,xd,_⟩ := am_total w (cq_axis w px) d
  obtain ⟨t,pt,tt⟩ := cq_sqrt w (ro_times w px pd xd)
  obtain ⟨y,py,yy⟩ := cq_sqrt w pt
  obtain ⟨b,yt,_⟩ := am_total w (cq_axis w py) t
  obtain ⟨z,yb,_⟩ := am_total w (cq_axis w py) b
  have yv := am_move w yb am_refl am_refl (am_rev (am_assoc w yy yt tt yb))
  exact ⟨y,px,py,b,v,⟨t,yy,yt⟩,yv,xd⟩

/-- The predecessor of y is y⁴/d on the same positive line. -/
theorem trm_onto (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (py : ro_positive Q e o y) :
    ∃ x, trq_move Q e o d x y := by
  obtain ⟨a,ya⟩ := cq_eval w py
  obtain ⟨b,yb,_⟩ := am_total w (cq_axis w py) a
  have pb := ro_times w py (cq_pos w py ya) yb
  obtain ⟨i,_,_,_,_,id',_⟩ := am_inverse w (cq_axis w pd) pd.2
  obtain ⟨x,bi,_⟩ := am_total w (cq_axis w pb) i
  have xd := am_compose w bi id' (am_one_right w (cq_axis w pb))
  exact ⟨x,⟨ro_quot w pd.1 pb.1 pd.2 xd,
    fun r => pb.2 ((am_zero w xd).mpr (.inl r))⟩,py,a,b,ya,yb,xd⟩

theorem trm_four_eq (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : cq_cube Q e o x a) (k : cq_cube Q e o y b)
    (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    SameRow Q u v ↔ SameRow Q x y := by
  refine ⟨?_,fun r => am_congr w xa yb r (cq_agree w h k r)⟩
  intro uv
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|lt|gt
  · exact r
  · exact False.elim (ro_strict w ((cq_four_lt w px py h k xa yb).mpr lt) uv)
  exact False.elim (ro_strict w ((cq_four_lt w py px k h yb xa).mpr gt) (am_rev uv))

theorem trm_order (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v) :
    ro_less Q e o x y ↔ ro_less Q e o u v := by
  obtain ⟨_,pu,_,_,hu,ua,xd⟩ := xu
  obtain ⟨_,pv,_,_,hv,vb,yd⟩ := yv
  have rd := cq_axis w pd
  exact (ro_dilate w pd (ah_reverse w rd xd) (ah_reverse w rd yd)).trans
    (cq_four_lt w pu pv hu hv ua vb)

theorem trm_rows (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,pu,_,_,hu,ua,xd⟩ := xu
  obtain ⟨_,pv,_,_,hv,vb,yd⟩ := yv
  have rd := cq_axis w pd
  exact (am_cancel w pd.2 (ah_reverse w rd xd) (ah_reverse w rd yd)).trans
    (trm_four_eq w pu pv hu hv ua vb)

/-- The three possible comparisons with the next row are decided
    by the position of the current cube relative to the target. -/
theorem trm_sign (w : rw_marked Q e o f M D P)
    (_pd : ro_positive Q e o d) (xy : trq_move Q e o d x y) (xa : cq_cube Q e o x a) :
    (ro_less Q e o x y ↔ ro_less Q e o a d) ∧
    (ro_less Q e o y x ↔ ro_less Q e o d a) ∧
    (SameRow Q x y ↔ SameRow Q a d) := by
  obtain ⟨px,py,_,_,yb,yv,xd⟩ := xy
  obtain ⟨u,xu,_⟩ := am_total w (cq_axis w px) a
  exact ⟨(cq_four_lt w px py xa yb xu yv).symm.trans (ro_dilate w px xu xd).symm,
    (cq_four_lt w py px yb xa yv xu).symm.trans (ro_dilate w px xd xu).symm,
    (trm_four_eq w px py xa yb xu yv).symm.trans (am_cancel w px.2 xu xd).symm⟩

#print axioms trm_next
#print axioms trm_onto
#print axioms trm_four_eq
#print axioms trm_order
#print axioms trm_rows
#print axioms trm_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
