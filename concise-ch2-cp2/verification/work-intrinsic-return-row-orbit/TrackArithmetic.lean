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

theorem trq_two (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    ro_positive Q e o d := ro_rise w (ro_unit w).1 (ro_unit w) ee

theorem trq_rise (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    ro_less Q e o e d := ⟨e,ro_unit w,ee⟩

theorem trq_irrefl (w : rw_marked Q e o f M D P) (x : X) : ¬ ro_less Q e o x x :=
  fun l => ro_strict w l am_refl

theorem trq_total (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) :
    ro_less Q e o x y ∨ ¬ ro_less Q e o x y := by
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact .inr (fun h => ro_strict w h r)
  · exact .inl l
  exact .inr (ro_reverse w g)

theorem trq_split (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) (h : ¬ ro_less Q e o y x) :
    SameRow Q x y ∨ ro_less Q e o x y := by
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with r|l|g
  · exact .inl r
  · exact .inr l
  exact False.elim (h g)

theorem trq_above (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (sy : am_star Q e o y y) (h : ¬ ro_less Q e o y x) :
    ro_positive Q e o y := by
  rcases ro_total w (ro_self w px.1) sy with r|l|g
  · exact ro_pos_transfer w px r
  · exact (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp px) l)
  exact False.elim (h g)

theorem trq_lt_le (w : rw_marked Q e o f M D P)
    (py : ro_positive Q e o y) (pz : ro_positive Q e o z)
    (l : ro_less Q e o x y) (h : ¬ ro_less Q e o z y) : ro_less Q e o x z := by
  rcases trq_split w py pz h with r|g
  · exact ro_lt_rows w l am_refl r
  exact ro_trans w l g

theorem trq_le_lt (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (h : ¬ ro_less Q e o y x) (l : ro_less Q e o y z) : ro_less Q e o x z := by
  rcases trq_split w px py h with r|g
  · exact ro_lt_rows w l (am_rev r) am_refl
  exact ro_trans w g l

theorem trq_ratio (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y) :
    ∃ z, ro_positive Q e o z ∧ am_mul Q e o x z y := by
  obtain ⟨a,ra,ha,_,xa,_,_⟩ := am_inverse w (cq_axis w px) px.2
  obtain ⟨z,az,_⟩ := am_total w ra y
  have xz : am_mul Q e o x z y := by
    obtain ⟨u,m,_⟩ := am_total w (cq_axis w px) z
    exact am_move w m am_refl am_refl (am_rev (am_assoc w xa az am_one_left m))
  have pa : ro_positive Q e o a :=
    ⟨ro_quot w px.1 (ro_unit w).1 px.2 (ah_reverse w ra xa),ha⟩
  exact ⟨z,ro_times w pa py az,xz⟩

/-- Each step contributes its own positive difference. -/
def trq_gap (Q : X → X → Prop) (e o d a : X) :=
  ∃ x y, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧ IntrinsicSum Q x a y

def trq_fine (Q : X → X → Prop) (e o d : X) :=
  ∀ b, ro_positive Q e o b → ∃ a, trq_gap Q e o d a ∧ ro_less Q e o a b

def trq_approach (Q : X → X → Prop) (e o d s : X) :=
  cq_upper Q e o (trq_orbit Q e o d) s ∧
  ∀ b, am_star Q e o b b → ro_less Q e o b s → ∃ x, trq_orbit Q e o d x ∧ ro_less Q e o b x

theorem trq_first : trq_orbit Q e o d e := fun _ z _ => z _ am_refl

theorem trq_push (h : trq_orbit Q e o d x) (m : trq_move Q e o d x y) :
    trq_orbit Q e o d y := fun _ z step => step x y (h _ z step) m

theorem trq_induct (h : trq_orbit Q e o d x) (S : X → Prop)
    (init : ∀ a, SameRow Q a e → S a)
    (step : ∀ a b, trq_orbit Q e o d a → S a → trq_move Q e o d a b → S b) : S x :=
  (h (fun a => trq_orbit Q e o d a ∧ S a)
    (fun _ r => ⟨fun _ z _ => z _ r,init _ r⟩)
    (fun _ _ p m => ⟨trq_push p.1 m,step _ _ p.1 p.2 m⟩)).2

#print axioms trq_two
#print axioms trq_rise
#print axioms trq_irrefl
#print axioms trq_total
#print axioms trq_split
#print axioms trq_above
#print axioms trq_lt_le
#print axioms trq_le_lt
#print axioms trq_ratio
#print axioms trq_gap
#print axioms trq_fine
#print axioms trq_approach
#print axioms trq_first
#print axioms trq_push
#print axioms trq_induct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
