import TrackOrbit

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

/-- This negative formulation does not extract a particular step. -/
def trq_thin (Q : X → X → Prop) (e o d : X) :=
  ¬ ∃ b, ro_positive Q e o b ∧ ∀ a, trq_gap Q e o d a → ¬ ro_less Q e o a b

/-- Either a step is already small or the distance travelled exceeds
    the current multiple of the proposed lower bound. -/
theorem trq_walk (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pa : ro_positive Q e o a) (hn : rc_count Q e o n) :
    (∃ b, trq_gap Q e o d b ∧ ro_less Q e o b a) ∨
      ∃ x t, trq_orbit Q e o d x ∧ am_mul Q e o a n t ∧ ro_less Q e o t x := by
  have ra := cq_axis w pa
  refine hn (fun m => (∃ b, trq_gap Q e o d b ∧ ro_less Q e o b a) ∨
    ∃ x t, trq_orbit Q e o d x ∧ am_mul Q e o a m t ∧ ro_less Q e o t x) ?_ ?_
  · intro m r
    exact .inr ⟨e,o,trq_first,am_move w (am_zero_right w ra) am_refl (am_rev r) am_refl,
      (ro_pos_iff w).mp (ro_unit w)⟩
  rintro m k (done|⟨x,t,hx,mt,tx⟩) step
  · exact .inl done
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  obtain ⟨b,pb,xb⟩ := grow y xy
  rcases trq_total w pb pa with l|h
  · exact .inl ⟨b,⟨x,y,hx,xy,xb⟩,l⟩
  obtain ⟨u,ta⟩ := (an_group w).reversible.total t a
  obtain ⟨z,xa⟩ := (an_group w).reversible.total x a
  have uz := (ro_translate w (an_swap w ta) (an_swap w xa)).mp tx
  have yz : ¬ ro_less Q e o y z := fun l => h ((ro_translate w xb xa).mpr l)
  exact .inr ⟨y,u,trq_push hx xy,(rc_mul_step w step mt).mpr ta,
    trq_lt_le w (ro_rise w px.1 pa xa) xy.2.1 uz yz⟩

theorem trq_drive (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pa : ro_positive Q e o a) :
    ∃ b, ro_positive Q e o b ∧ ∀ n, rc_count Q e o n → ro_less Q e o b n →
      ∃ t, trq_gap Q e o d t ∧ ro_less Q e o t a := by
  obtain ⟨b,pb,ab⟩ := trq_ratio w pa (trq_two w ee)
  refine ⟨b,pb,?_⟩
  intro n hn l
  rcases trq_walk w ee pa hn with done|⟨x,t,hx,m,tx⟩
  · exact done
  exact False.elim (ro_reverse w ((ro_dilate w pa ab m).mp l)
    (ro_trans w tx (trq_inside w ee hx)))

theorem trq_marks_fine (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (unb : tr_marks Q e o) : trq_fine Q e o d := by
  intro a pa
  obtain ⟨b,pb,h⟩ := trq_drive w ee pa
  obtain ⟨n,hn,l⟩ := unb b pb
  exact h n hn l

theorem trq_free_thin (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (unb : tr_free Q e o) : trq_thin Q e o d := by
  rintro ⟨a,pa,bound⟩
  obtain ⟨b,pb,h⟩ := trq_drive w ee pa
  apply unb
  refine ⟨b,ro_self w pb.1,?_⟩
  intro n hn l
  obtain ⟨t,ht,lt⟩ := h n hn l
  exact bound _ ht lt

theorem trq_approx_lub (h : trq_approach Q e o d s) :
    cq_lub Q e o (trq_orbit Q e o d) s := by
  refine ⟨h.1,?_⟩
  intro b cap lt
  obtain ⟨x,hx,bx⟩ := h.2 _ cap.1 lt
  exact cap.2 x hx bx

/-- Moving an upper bound down by a proposed gap tests whether any
    iterate lies above the smaller bound. -/
theorem trq_drop (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (u : cq_upper Q e o (trq_orbit Q e o d) s)
    (pa : ro_positive Q e o a) :
    ∃ b, am_star Q e o b b ∧ ro_less Q e o b s ∧
      (∀ x, trq_orbit Q e o d x → ro_less Q e o b x →
      ∃ t, trq_gap Q e o d t ∧ ro_less Q e o t a) := by
  obtain ⟨b,ab⟩ := (an_group w).reversible.onto a s
  have ba := an_swap w ab
  refine ⟨b,ro_difference w (ro_self w pa.1) u.1 ab,⟨a,pa,ba⟩,?_⟩
  intro x hx bx
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w (trq_two w ee) px
  obtain ⟨t,_,xt⟩ := grow _ xy
  obtain ⟨z,xa⟩ := (an_group w).reversible.total x a
  have sz := (ro_translate w ab (an_swap w xa)).mp bx
  have ps := trq_above w (ro_unit w) u.1 (u.2 _ trq_first)
  have yz := trq_le_lt w xy.2.1 ps (u.2 _ (trq_push hx xy)) sz
  exact ⟨t,⟨x,y,hx,xy,xt⟩,(ro_translate w xt xa).mpr yz⟩

theorem trq_lub_thin (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : cq_lub Q e o (trq_orbit Q e o d) s) : trq_thin Q e o d := by
  rintro ⟨a,pa,lb⟩
  obtain ⟨b,sb,bs,drop⟩ := trq_drop w ee h.1 pa
  apply h.2 b _ bs
  refine ⟨sb,?_⟩
  intro x hx bx
  obtain ⟨t,ht,l⟩ := drop _ hx bx
  exact lb t ht l

theorem trq_approx_fine (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (h : trq_approach Q e o d s) : trq_fine Q e o d := by
  intro a pa
  obtain ⟨b,sb,bs,drop⟩ := trq_drop w ee h.1 pa
  obtain ⟨x,hx,bx⟩ := h.2 _ sb bs
  exact drop x hx bx

#print axioms trq_thin
#print axioms trq_walk
#print axioms trq_drive
#print axioms trq_marks_fine
#print axioms trq_free_thin
#print axioms trq_approx_lub
#print axioms trq_drop
#print axioms trq_lub_thin
#print axioms trq_approx_fine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
