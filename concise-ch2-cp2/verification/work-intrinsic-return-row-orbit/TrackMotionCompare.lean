import TrackMotionCells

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

/-- The two actual column entries give a positive ratio z satisfying
    y³ z = x³. The denominator is nonzero by positivity of y. -/
theorem trm_ratio_law (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (h : trm_ratio Q e o K L x y z) :
    ro_positive Q e o z ∧ ∃ a c, cq_cube Q e o x a ∧ cq_cube Q e o y c ∧ am_mul Q e o c z a := by
  obtain ⟨a,_,c,_,kx,ky,ad⟩ := h
  have xa := ((trm_cell_iff w read px).mp kx).1
  obtain ⟨yc,cd⟩ := (trm_cell_iff w read py).mp ky
  have pa := cq_pos w px xa
  have pc := cq_pos w py yc
  exact ⟨ro_times w pa (trm_inv_pos w pc cd) ad,a,c,xa,yc,
    raq_cross w ad cd (am_one_right w (cq_axis w pa))⟩

theorem trm_cube_move (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u)
    (xa : cq_cube Q e o x a) (ub : cq_cube Q e o u b) (dc : cq_cube Q e o d c) :
    trq_move Q e o c a b := by
  obtain ⟨_,xx,xi⟩ := xa
  obtain ⟨_,uu,uj⟩ := ub
  obtain ⟨_,dd,dk⟩ := dc
  exact trm_pair w xu (trm_product w xu xu xx uu dd) xi uj dk

theorem trm_name (w : rw_marked Q e o f M D P)
    (xu : trq_move Q e o d x u) (r : SameRow Q u v) : trq_move Q e o d x v := by
  obtain ⟨px,pu,a,b,⟨c,uu,uc⟩,ua,xd⟩ := xu
  exact ⟨px,ro_pos_transfer w pu r,a,b,
    ⟨c,am_move w uu r r am_refl,am_move w uc r am_refl am_refl⟩,
    am_move w ua r am_refl am_refl,xd⟩

/-- A simultaneous step with any common positive target cancels that
    target from the ratio. The new reading is the old one's fourth root. -/
theorem trm_ratio_move (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (xy : trm_ratio Q e o K L x y a) (uv : trm_ratio Q e o K L u v i) :
    trq_move Q e o e a i := by
  obtain ⟨pa,p,q,xp,yq,qa⟩ := trm_ratio_law w read xu.1 yv.1 xy
  obtain ⟨_,r,s,ur,vs,si⟩ := trm_ratio_law w read xu.2.1 yv.2.1 uv
  obtain ⟨c,dc⟩ := cq_eval w pd
  have pc := cq_pos w pd dc
  have ps := cq_pos w yv.2.1 vs
  have pr := trm_cube_move w xu xp ur dc
  have qs := trm_cube_move w yv yq vs dc
  obtain ⟨j,aj⟩ := trm_next w (ro_unit w) pa
  obtain ⟨l,sj,_⟩ := am_total w (cq_axis w ps) j
  have pl := trm_pair w qs aj qa sj (am_one_right w (cq_axis w pc))
  have lr := (trm_rows w pc pl pr).mp am_refl
  exact trm_name w aj ((am_cancel w ps.2 sj si).mpr lr)

/-- Both orders and equality are read on simultaneous pairs of actual
    table outputs. All four input labels move under the same target. -/
theorem trm_compare (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pd : ro_positive Q e o d)
    (xu : trq_move Q e o d x u) (yv : trq_move Q e o d y v)
    (zr : trq_move Q e o d z r) (ts : trq_move Q e o d t s)
    (xy : trm_ratio Q e o K L x y a) (zt : trm_ratio Q e o K L z t b)
    (uv : trm_ratio Q e o K L u v i) (rs : trm_ratio Q e o K L r s j) :
    (SameRow Q a b ↔ SameRow Q i j) ∧ (ro_less Q e o a b ↔ ro_less Q e o i j) := by
  have ai := trm_ratio_move w read pd xu yv xy uv
  have bj := trm_ratio_move w read pd zr ts zt rs
  exact ⟨trm_rows w (ro_unit w) ai bj,trm_order w (ro_unit w) ai bj⟩

#print axioms trm_ratio_law
#print axioms trm_cube_move
#print axioms trm_name
#print axioms trm_ratio_move
#print axioms trm_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
