import TrackArithmetic
import TrackMotion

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

/-- The first strict step is propagated by order preservation. -/
theorem trq_grow (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) :
    ro_positive Q e o x ∧ (¬ ro_less Q e o x e) ∧
      ∀ y, trq_move Q e o d x y → ro_less Q e o x y := by
  have pd := trq_two w ee
  have pe := ro_unit w
  obtain ⟨v,ev⟩ := trm_next w pd pe
  have lt := (trm_sign w pd ev cq_one).1.mpr (trq_rise w ee)
  refine h (fun a => ro_positive Q e o a ∧ (¬ ro_less Q e o a e) ∧
    ∀ b, trq_move Q e o d a b → ro_less Q e o a b) ?_ ?_
  · intro a r
    exact ⟨ro_pos_transfer w pe (am_rev r),fun l => ro_strict w l r,fun _ ab =>
      ro_lt_rows w lt (am_rev r) ((trm_rows w pd ev ab).mp (am_rev r))⟩
  rintro a b ⟨pa,na,t⟩ ab
  have l := t b ab
  exact ⟨ab.2.1,ro_reverse w (trq_le_lt w pe pa na l),fun _ bc => (trm_order w pd ab bc).mp l⟩

theorem trq_under (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) (xa : cq_cube Q e o x a) : ro_less Q e o a d := by
  have u := trq_grow w ee h
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) u.1
  exact (trm_sign w (trq_two w ee) xy xa).1.mp (u.2.2 _ xy)

theorem trq_inside (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : ro_less Q e o x d := by
  obtain ⟨px,n,_⟩ := trq_grow w ee h
  rcases trq_split w (ro_unit w) px n with r|l
  · exact ro_lt_rows w (trq_rise w ee) r am_refl
  obtain ⟨a,xa⟩ := cq_eval w px
  exact ro_trans w ((cq_grow w px xa).1 l) (trq_under w ee h xa)

theorem trq_band (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : tr_band Q e o d x :=
  ⟨(trq_grow w ee h).1,(trq_grow w ee h).2.1,ro_reverse w (trq_inside w ee h)⟩

theorem trq_cut (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_orbit Q e o d x) : cq_cut Q e o d x := by
  have px := (trq_grow w ee h).1
  obtain ⟨a,xa⟩ := cq_eval w px
  exact ⟨px,a,xa,ro_reverse w (trq_under w ee h xa)⟩

theorem trq_gap_pos (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_gap Q e o d a) : ro_positive Q e o a := by
  obtain ⟨x,y,hx,xy,xa⟩ := h
  have lt := (trq_grow w ee hx).2.2 _ xy
  exact (ro_pos_iff w).mpr ((ro_translate w ((an_group w).reversible.zero (ra_origin w) x).2 xa).mpr lt)

/-- The orbit is bounded above. A least bound has to be fixed, since
    both the update and its inverse carry upper bounds to upper bounds. -/
theorem trq_limit (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : cq_lub Q e o (trq_orbit Q e o d) s) :
    ro_positive Q e o s ∧ cq_cube Q e o s d := by
  have pd := trq_two w ee
  have ps := trq_above w (ro_unit w) h.1.1 (h.1.2 _ trq_first)
  obtain ⟨u,su⟩ := trm_next w pd ps
  obtain ⟨t,ts⟩ := trm_onto w pd ps
  have pu : cq_upper Q e o (trq_orbit Q e o d) u := by
    refine ⟨ro_self w su.2.1.1,?_⟩
    intro x hx l
    obtain ⟨y,xy⟩ := trm_next w pd (trq_grow w ee hx).1
    have uy := ro_trans w l ((trq_grow w ee hx).2.2 _ xy)
    exact h.1.2 _ hx ((trm_order w pd su xy).mpr uy)
  have pt : cq_upper Q e o (trq_orbit Q e o d) t := by
    refine ⟨ro_self w ts.1.1,?_⟩
    intro x hx l
    obtain ⟨y,xy⟩ := trm_next w pd (trq_grow w ee hx).1
    exact h.1.2 _ (trq_push hx xy) ((trm_order w pd ts xy).mp l)
  obtain ⟨a,_,sa,ab,sb⟩ := su.2.2
  have eq : SameRow Q s u := by
    rcases trq_split w ps su.2.1 (h.2 _ pu) with r|l
    · exact r
    exact False.elim (h.2 _ pt ((trm_order w pd ts su).mpr l))
  obtain ⟨z,uz,ut⟩ := sa
  have ss := am_move w uz (am_rev eq) (am_rev eq) am_refl
  have sz := am_move w ut (am_rev eq) am_refl am_refl
  have ad := (am_cancel w ps.2 (am_move w ab (am_rev eq) am_refl am_refl) sb).mpr am_refl
  exact ⟨ps,z,ss,am_move w sz am_refl am_refl ad⟩

#print axioms trq_grow
#print axioms trq_under
#print axioms trq_inside
#print axioms trq_band
#print axioms trq_cut
#print axioms trq_gap_pos
#print axioms trq_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
