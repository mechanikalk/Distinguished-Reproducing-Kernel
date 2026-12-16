import RowAreaRead
import RowShear
import RowStep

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

variable {R₀ : X → X → X → X → Prop}

/-- Every legal comparison is invariant under shears, and the converse
    uses the same stationary contact tests on the original names. -/
theorem raq_tests (w : rw_marked Q e o f M D P) :
    ev_test Q A ↔ rsh_test Q e o A := by
  constructor
  · intro h
    exact ⟨fun x y z s => h.1 x y z ((rsp_iff w).mpr s),
      fun x y z s => h.2.1 x y z ((rsp_iff w).mpr s),h.2.2⟩
  intro h
  exact ⟨fun x y z s => h.1 x y z ((rsp_iff w).mp s),
    fun x y z s => h.2.1 x y z ((rsp_iff w).mp s),h.2.2⟩

theorem raq_link (w : rw_marked Q e o f M D P) : raq_bridge Q e f o := by
  intro x y u v a h
  constructor
  · intro r
    obtain ⟨b,g⟩ := wa_total w x y
    have ub := r _ ((raq_tests w).mpr (rsh_invariant w b)) g
    exact wa_compat w g am_refl am_refl (wa_unique w ub h)
  intro g A test t
  exact rsh_complete w g h ((raq_tests w).mp test) t

theorem raq_compact (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_value Q R₀ e x y z ↔ ac_compact Q e o x y z := by
  obtain ⟨a,p,_⟩ := (ac_total w x y).1
  have h : Aligned Q e a := by
    obtain ⟨b,_,q,d,_,qq,qd⟩ := p
    exact am_closed w qd (am_closed w qq (ad_axis w qq))
  constructor
  · intro rz
    have az := (raq_second w (raq_link w) r p).mp rz
    exact (ac_move w am_refl am_refl (am_congr w (am_one_right w h) az am_refl am_refl)).1 p
  intro g
  exact (raq_second w (raq_link w) r p).mpr
    (am_move w (am_one_right w h) am_refl am_refl (ac_compact_unique w p g))

theorem raq_inverse (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (p : ac_compact Q e o x y a) :
    rf_inverse Q (rf_action Q R₀ x y) e z ↔ ac_recip Q e o a z := by
  have read : ∀ i j, rf_reproduce Q (rf_action Q R₀ x y) i j ↔ am_mul Q e o a i j :=
    fun _ _ => raq_second w (raq_link w) r p
  constructor
  · rintro (⟨zo,h⟩|h)
    · have az := (read _ _).mp h
      have eq := am_congr w (am_one_right w (ad_axis w az)) az am_refl am_refl
      exact .inl ⟨am_trans eq ((am_is_zero w).mp zo),(am_is_zero w).mp zo⟩
    exact .inr ((read _ _).mp h)
  rintro (⟨ao,zo⟩|h)
  · exact .inl ⟨(am_is_zero w).mpr zo,(read _ _).mpr (.inl ⟨ao,zo⟩)⟩
  exact .inr ((read _ _).mpr h)

theorem raq_partner (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rf_partner Q R₀ e x y z ↔ ac_partner Q e o x y z := by
  constructor
  · rintro ⟨t,c,i⟩
    obtain ⟨a,p,_⟩ := (ac_total w t y).1
    exact (ac_dual_iff w ((raq_cycle w r).mp c) p).mpr ((raq_inverse w r p).mp i)
  intro h
  obtain ⟨t,s,_⟩ := (an_group w).inverse x
  obtain ⟨a,p,_⟩ := (ac_total w t y).1
  exact ⟨t,(raq_cycle w r).mpr s,(raq_inverse w r p).mpr (ac_duality w s p h)⟩

#print axioms raq_tests
#print axioms raq_link
#print axioms raq_compact
#print axioms raq_inverse
#print axioms raq_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
