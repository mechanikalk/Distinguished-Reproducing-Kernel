import ReturnOrderPower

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

theorem rpow_vanish (w : rw_marked Q e o f M D P)
    (p : rpow_at Q e o x a y) (na : ¬ SameRow Q a o) :
    SameRow Q y o ↔ SameRow Q x o := by
  constructor
  · refine p.2 (fun _ u => SameRow Q u o → SameRow Q x o) ?_ ?_
    · exact fun _ _ _ ue r => (am_one_live w (am_trans (am_rev ue) r)).elim
    exact fun _ _ _ _ ih _ m r => ((am_zero w m).mp r).elim id ih
  intro xo
  rcases rpow_cases p with ⟨ao,_⟩|⟨_,_,_,_,m⟩
  · exact (na ao).elim
  exact (am_zero w m).mpr (.inl xo)

theorem rpow_unit (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    rpow_at Q e o e a e :=
  ha (fun b => rpow_at Q e o e b e) (fun _ bo => rpow_null am_unit bo am_refl)
    (fun _ _ p s => rpow_succ p s (am_one_right w am_unit))

theorem rpow_positive (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (p : rpow_at Q e o x a y) : ro_positive Q e o y :=
  p.2 (fun _ u => ro_positive Q e o u)
    (fun _ _ _ ue => ro_pos_transfer w (ro_unit w) (am_rev ue))
    (fun _ _ _ _ ih _ m => ro_times w px ih m)

theorem rpow_above (w : rw_marked Q e o f M D P)
    (ex : ro_less Q e o e x) (p : rpow_at Q e o x a y) (na : ¬ SameRow Q a o) :
    ro_less Q e o e y := by
  have px := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ex)
  refine rpow_induct p (fun b u => ¬ SameRow Q b o → ro_less Q e o e u)
    (fun _ _ bo _ n => (n bo).elim) ?_ na
  intro b c u v h ih _ m _
  have uv := (ro_dilate w (rpow_positive w px h) (am_one_right w (rpow_axis w h))
    (ah_reverse w (rpow_axis w h) m)).mp ex
  rcases ro_cases w b with bo|nb
  · exact ro_lt_rows w uv ((rpow_zero_iff w h.1 bo).mp h) am_refl
  exact ro_trans w (ih nb) uv

/-- Any scalar strictly greater than the mark gives increasing powers
    on the whole generated count domain. -/
theorem rpow_increasing (w : rw_marked Q e o f M D P) (ex : ro_less Q e o e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) (ab : ro_less Q e o a b) :
    ro_less Q e o y z := by
  obtain ⟨d,hd,nd,s⟩ := (roc_gap w (rpow_count p) (rpow_count q)).mp ab
  obtain ⟨u,_,r,_⟩ := rpow_total w p.1 hd
  have px := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ex)
  exact (ro_dilate w (rpow_positive w px p) (am_one_right w (rpow_axis w p))
    ((rpow_add_iff w p r s).mp q)).mp (rpow_above w ex r nd)

theorem rpow_reflect (w : rw_marked Q e o f M D P) (ex : ro_less Q e o e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) :
    SameRow Q y z ↔ SameRow Q a b := by
  refine ⟨?_,rpow_congr w p q am_refl⟩
  intro yz
  rcases ro_total w (rc_self w (rpow_count p)) (rc_self w (rpow_count q)) with r|lt|gt
  · exact r
  · exact (ro_strict w (rpow_increasing w ex p q lt) yz).elim
  exact (ro_strict w (rpow_increasing w ex q p gt) (am_rev yz)).elim

theorem rpow_faithful (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e x)
    (p : rpow_at Q e o x a y) (q : rpow_at Q e o x b z) :
    SameRow Q y z ↔ SameRow Q a b :=
  rpow_reflect w (roc_next w ee) p q



/-- Doubling supplies a distinguished sequence of nonzero count rows.
    Comparing its readings recovers the order and equality of exponents. -/
theorem rpow_readings (h : Concise.ContactInput.rows Q) :
    ∃ e o x, IntrinsicSum Q e e x ∧ rc_count Q e o x ∧
      (∀ a, rc_count Q e o a →
        ∃ y, rpow_at Q e o x a y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o) ∧
      ∀ a b y z, rpow_at Q e o x a y → rpow_at Q e o x b z →
        (SameRow Q y z ↔ SameRow Q a b) ∧ (ro_less Q e o y z ↔ ro_less Q e o a b) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨x,ee⟩ := (an_group w).reversible.total e e
  have hx := rc_succ (rc_one w) ee
  have ex := roc_next w ee
  refine ⟨e,o,x,ee,hx,?_,?_⟩
  · intro a ha
    obtain ⟨y,_,p,_⟩ := rpow_total w (rc_axis w hx) ha
    have px := ro_rise w (ro_unit w).1 (ro_unit w) ee
    exact ⟨y,p,rpow_closed w hx p,(rpow_positive w px p).2⟩
  intro a b y z p q
  refine ⟨rpow_faithful w ee p q,?_,rpow_increasing w ex p q⟩
  intro yz
  rcases ro_total w (rc_self w (rpow_count p)) (rc_self w (rpow_count q)) with r|lt|gt
  · exact (ro_strict w yz ((rpow_faithful w ee p q).mpr r)).elim
  · exact lt
  exact (ro_reverse w yz (rpow_increasing w ex q p gt)).elim

#print axioms rpow_vanish
#print axioms rpow_unit
#print axioms rpow_positive
#print axioms rpow_above
#print axioms rpow_increasing
#print axioms rpow_reflect
#print axioms rpow_faithful
#print axioms rpow_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
