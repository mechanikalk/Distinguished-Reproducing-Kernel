import TrackMotionCompare
import TrackLimit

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

theorem trq_cube_eq (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xa : cq_cube Q e o x a) (yb : cq_cube Q e o y b) :
    SameRow Q a b ↔ SameRow Q x y := by
  refine ⟨?_,cq_agree w xa yb⟩
  intro ab
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact r
  · exact False.elim (ro_strict w (cq_strict w px py xa yb l) ab)
  exact False.elim (ro_strict w (cq_strict w py px yb xa g) (am_rev ab))

/-- A step can be requested by either of two balances against the
    doubled input. The balance itself does not mention a fourth root. -/
theorem trq_balance (w : rw_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xx : IntrinsicSum Q x x z) (cell : trm_cell Q e o K L y a b) :
    (trq_move Q e o d x y ↔ am_mul Q e o y a z) ∧
    (trq_move Q e o d x y ↔ am_mul Q e o z b y) := by
  obtain ⟨ya,ab⟩ := (trm_cell_iff w r py).mp cell
  have xd := (rc_mul_step w ee (am_one_right w (cq_axis w px))).mpr xx
  have h : trq_move Q e o d x y ↔ am_mul Q e o y a z := by
    refine ⟨?_,fun m => ⟨px,py,a,z,ya,m,xd⟩⟩
    rintro ⟨_,_,_,_,yc,m,n⟩
    exact am_move w m am_refl (cq_agree w yc ya am_refl) (am_congr w n xd am_refl am_refl)
  have rb := cq_axis w (trm_inv_pos w (cq_pos w py ya) ab)
  have rz := am_closed w xd (cq_axis w (trq_two w ee))
  refine ⟨h,h.trans ⟨?_,?_⟩⟩
  · exact fun m => am_compose w m ab (am_one_right w (cq_axis w py))
  exact fun m => am_compose w m (ah_reverse w rb ab) (am_one_right w rz)

/-- Literal equality of a ratio with its moved value is more restrictive
    than the simultaneous comparison law. It characterizes equal inputs. -/
theorem trq_ratio_fixed (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : trm_ratio Q e o K L x y a) (uv : trm_ratio Q e o K L u v i) :
    SameRow Q a i ↔ SameRow Q x y := by
  have ai := trm_ratio_move w read pd xu yv xy uv
  obtain ⟨pa,p,q,xp,yq,qa⟩ := trm_ratio_law w read xu.1 yv.1 xy
  obtain ⟨b,ab⟩ := cq_eval w pa
  have pq := cq_pos w yv.1 yq
  exact (trm_sign w (ro_unit w) ai ab).2.2.trans
    ((trq_cube_eq w pa (ro_unit w) ab cq_one).trans
      ((am_cancel w pq.2 qa (am_one_right w (cq_axis w pq))).trans
        (trq_cube_eq w xu.1 yv.1 xp yq)))

/-- There is strict growth of the compact reading at every step. Its
    opposite input in the other table gives a strictly smaller reciprocal. -/
theorem trq_new_values (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (h : trm_cell Q e o K L x a b) (j : trm_cell Q e o K L y c t) :
    ro_less Q e o a c ∧ ro_less Q e o c d ∧ ro_less Q e o t b := by
  obtain ⟨xa,ab⟩ := (trm_cell_iff w read xy.1).mp h
  obtain ⟨yc,ct⟩ := (trm_cell_iff w read xy.2.1).mp j
  have ac := cq_strict w xy.1 xy.2.1 xa yc ((trq_grow w ee hx).2.2 _ xy)
  have pc := cq_pos w xy.2.1 yc
  have pb := trm_inv_pos w (cq_pos w xy.1 xa) ab
  obtain ⟨p,cb,_⟩ := am_total w (cq_axis w pc) b
  have rb := cq_axis w pb
  exact ⟨ac,trq_under w ee (trq_push hx xy) yc,
    (ro_dilate w pc ct cb).mpr ((ro_dilate w pb (ah_reverse w rb ab) (ah_reverse w rb cb)).mp ac)⟩

#print axioms trq_cube_eq
#print axioms trq_balance
#print axioms trq_ratio_fixed
#print axioms trq_new_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
