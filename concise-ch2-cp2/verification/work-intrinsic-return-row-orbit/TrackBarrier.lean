import TrackDrive
import TrackLower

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

theorem trq_fine_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_fine Q e o d ↔ tr_marks Q e o := by
  refine ⟨?_,trq_marks_fine w ee⟩
  intro fine b pb
  obtain ⟨δ,pδ,h⟩ := tre_counts w ee pb
  obtain ⟨a,ha,l⟩ := fine δ pδ
  exact h a ha l

theorem trq_thin_iff (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    trq_thin Q e o d ↔ tr_free Q e o := by
  refine ⟨?_,trq_free_thin w ee⟩
  rintro thin ⟨b,sb,upper⟩
  have pb := trq_above w (ro_unit w) sb (upper _ (rc_one w))
  obtain ⟨δ,pδ,h⟩ := tre_counts w ee pb
  apply thin
  refine ⟨δ,pδ,?_⟩
  intro a ha l
  obtain ⟨n,hn,bn⟩ := h a ha l
  exact upper _ hn bn

theorem trq_no_cap (w : rw_marked Q e o f M D P) (h : tr_marks Q e o) : tr_free Q e o := by
  rintro ⟨b,sb,upper⟩
  obtain ⟨n,hn,l⟩ := h b (trq_above w (ro_unit w) sb (upper _ (rc_one w)))
  exact upper _ hn l

/-- If x ≤ b, the increase at x is at least the increase at b.
    The two outputs need only lie between one and two. -/
theorem trq_compare_steps (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (xu : trq_move Q e o d x u) (bv : trq_move Q e o d b v)
    (bu : tr_band Q e o d u) (br : tr_band Q e o d v)
    (xg : IntrinsicSum Q x g u) (bh : IntrinsicSum Q b h v)
    (xb : ¬ ro_less Q e o b x) : ¬ ro_less Q e o g h := by
  intro gh
  have pd := trq_two w ee
  rcases trq_split w xu.1 bv.1 xb with r|l
  · have bg := (ag_rows w r am_refl ((trm_rows w pd xu bv).mp r)).mp xg
    exact trq_irrefl w v ((ro_translate w bg bh).mp gh)
  have uv := (trm_order w pd xu bv).mp l
  obtain ⟨a,pa,xa⟩ := l
  obtain ⟨c,pc,uc⟩ := uv
  obtain ⟨t,ua⟩ := (an_group w).reversible.total u a
  have bg := an_swap w (az_rotate w (an_swap w xg) xa ua)
  exact (tre_bound w ee xu bv bu br pa pc xa uc).1
    ((ro_translate w ua uc).mpr ((ro_translate w bg bh).mp gh))

/-- A point still below the cubic target provides a lower bound
    for the sizes of all steps taken from at or below that point. -/
theorem trq_barrier (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pb : ro_positive Q e o b) (eb : ¬ ro_less Q e o b e)
    (ba : cq_cube Q e o b a) (ad : ro_less Q e o a d) :
    ∃ h, ro_positive Q e o h ∧ ∀ x y g, trq_orbit Q e o d x →
      trq_move Q e o d x y → IntrinsicSum Q x g y →
      (¬ ro_less Q e o b x) → ¬ ro_less Q e o g h := by
  have pd := trq_two w ee
  obtain ⟨v,bv⟩ := trm_next w pd pb
  have l := (trm_sign w pd bv ba).1.mpr ad
  have ev := trq_le_lt w (ro_unit w) pb eb l
  have pv := bv.2.1
  obtain ⟨z,vz⟩ := trm_next w pd pv
  obtain ⟨c,vc⟩ := cq_eval w pv
  have cd := (trm_sign w pd vz vc).1.mp ((trm_order w pd bv vz).mp l)
  have vd := ro_trans w ((cq_grow w pv vc).1 ev) cd
  have band : tr_band Q e o d v := ⟨pv,ro_reverse w ev,ro_reverse w vd⟩
  obtain ⟨h,ph,bh⟩ := l
  exact ⟨h,ph,fun _ _ _ hx xy xg =>
    trq_compare_steps w ee xy bv (trq_band w ee (trq_push hx xy)) band xg bh⟩

/-- A witness to arbitrarily small increments makes the orbit cofinal
    below the target in the strict sense, even if the target has no root. -/
theorem trq_overtake (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (fine : trq_fine Q e o d) (pb : ro_positive Q e o b)
    (ba : cq_cube Q e o b a) (ad : ro_less Q e o a d) :
    ∃ x, trq_orbit Q e o d x ∧ ro_less Q e o b x := by
  rcases trq_total w pb (ro_unit w) with lt|eb
  · exact ⟨e,trq_first,lt⟩
  obtain ⟨h,ph,t⟩ := trq_barrier w ee pb eb ba ad
  obtain ⟨g,⟨x,y,hx,xy,xg⟩,gh⟩ := fine h ph
  exact ⟨x,hx,(trq_total w pb xy.1).resolve_right (fun no => t x y g hx xy xg no gh)⟩

/-- Absence of a common mark bound is enough for exact agreement
    of the entire upper comparison profile, with no chosen witness. -/
theorem trq_profile (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (free : tr_free Q e o) :
    cq_upper Q e o (trq_orbit Q e o d) b ↔ cq_upper Q e o (cq_cut Q e o d) b := by
  refine ⟨?_,fun u => ⟨u.1,fun _ h => u.2 _ (trq_cut w ee h)⟩⟩
  intro u
  have eb := u.2 _ trq_first
  have pb := trq_above w (ro_unit w) u.1 eb
  obtain ⟨a,ba⟩ := cq_eval w pb
  apply cq_cap w (trq_two w ee) pb ba
  intro ad
  obtain ⟨h,ph,t⟩ := trq_barrier w ee pb eb ba ad
  apply trq_free_thin w ee free
  refine ⟨h,ph,?_⟩
  rintro g ⟨x,y,hx,xy,xg⟩
  exact t x y g hx xy xg (u.2 _ hx)

#print axioms trq_fine_iff
#print axioms trq_thin_iff
#print axioms trq_no_cap
#print axioms trq_compare_steps
#print axioms trq_barrier
#print axioms trq_overtake
#print axioms trq_profile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
