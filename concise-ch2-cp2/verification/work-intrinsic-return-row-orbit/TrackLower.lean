import TrackEstimate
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

/-- A positive lower bound on a multiple forces the counting multiplier
    itself to be positive. This handles the zero mark constructively. -/
theorem tre_positive (w : rw_marked Q e o f M D P)
    (pg : ro_positive Q e o g) (pa : ro_positive Q e o a)
    (cn : rc_count Q e o n) (na : am_mul Q e o n a t)
    (lo : ¬ ro_less Q e o t g) : ro_positive Q e o n ∧ ro_positive Q e o t := by
  have sq := roc_nonnegative w cn
  have pt := trq_above w pg (ro_self w (ro_product w sq pa.1 na)) lo
  exact ⟨⟨sq,fun r => pt.2 ((am_zero w na).mpr (.inl r))⟩,pt⟩

/-- A counting multiple of every successive difference reaches the first
    difference. Each step composes the preceding multiplier with the
    one provided by the two-sided estimate. -/
theorem tre_lower (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (ev : trq_move Q e o d e v) (eg : IntrinsicSum Q e g v)
    (h : trq_gap Q e o d a) :
    ∃ n t, rc_count Q e o n ∧ am_mul Q e o n a t ∧ ¬ ro_less Q e o t g := by
  obtain ⟨x,y,hx,xy,xa⟩ := h
  have pg := trq_gap_pos w ee ⟨e,v,trq_first,ev,eg⟩
  have aux := trq_induct hx (fun i => ∀ j b, trq_move Q e o d i j → IntrinsicSum Q i b j →
      ∃ n t, rc_count Q e o n ∧ am_mul Q e o n b t ∧ ¬ ro_less Q e o t g)
  refine aux ?_ ?_ y a xy xa
  · intro i ie j b ij ib
    have jv := (trm_rows w (trq_two w ee) ij ev).mp ie
    have bg := (an_group w).cancel ((ag_rows w ie am_refl jv).mp ib) eg am_refl
    exact ⟨e,b,rc_one w,am_one_left,fun l => ro_strict w l bg⟩
  intro i j hi ih ij k b jk jb
  have hj := trq_push hi ij
  obtain ⟨c,pc,ic⟩ := (trq_grow w ee hi).2.2 _ ij
  obtain ⟨n,t,cn,nc,lo⟩ := ih j c ij ic
  have pb := trq_gap_pos w ee ⟨j,k,hj,jk,jb⟩
  obtain ⟨_,m,r,cm,mb,cr⟩ := tre_bound w ee ij jk (trq_band w ee hj)
    (trq_band w ee (trq_push hj jk)) pc pb ic jb
  obtain ⟨pn,pt⟩ := tre_positive w pg pc cn nc lo
  obtain ⟨u,nm,_⟩ := am_total w (cq_axis w pn) m
  obtain ⟨z,nr,_⟩ := am_total w (cq_axis w pn) r
  exact ⟨u,z,rc_mul w cn cm nm,am_compose w nm mb nr,
    tre_le_trans w pg pt lo (fun l => cr ((ro_dilate w pn nr nc).mpr l))⟩

/-- For each positive target, a single positive tolerance suffices.
    A step smaller than this tolerance exhibits a larger counting row. -/
theorem tre_counts (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d)
    (pb : ro_positive Q e o b) :
    ∃ δ, ro_positive Q e o δ ∧ ∀ a, trq_gap Q e o d a → ro_less Q e o a δ →
      ∃ n, rc_count Q e o n ∧ ro_less Q e o b n := by
  obtain ⟨v,ev⟩ := trm_next w (trq_two w ee) (ro_unit w)
  obtain ⟨g,pg,eg⟩ := (trq_grow w ee trq_first).2.2 _ ev
  obtain ⟨δ,pos,bd⟩ := trq_ratio w pb pg
  refine ⟨δ,pos,?_⟩
  intro a h ad
  obtain ⟨n,t,cn,na,lo⟩ := tre_lower w ee ev eg h
  have pa := trq_gap_pos w ee h
  have pt := (tre_positive w pg pa cn na lo).2
  obtain ⟨u,ba,_⟩ := am_total w (cq_axis w pb) a
  have ug := (ro_dilate w pb ba bd).mp ad
  have ra := cq_axis w pa
  exact ⟨n,cn,(ro_dilate w pa (ah_reverse w ra ba) (ah_reverse w ra na)).mpr
    (trq_lt_le w pg pt ug lo)⟩

#print axioms tre_positive
#print axioms tre_lower
#print axioms tre_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
