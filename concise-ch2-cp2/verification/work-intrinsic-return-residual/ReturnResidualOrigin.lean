import ReturnResidualStationary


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

/-- Before using any order comparison, the exceptional point is isolated.
    Under stationarity a bridge automatically preserves every probe,
    so the earlier stationary obstruction still applies. -/
theorem rs_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o := by
  obtain ⟨ro,lost⟩ := rs_exception sym neq sh loc turn off
  have fixed : rb_still Q o := by
    intro M N m z oz
    have rz := ct_aligned neq loc ((m.1.2.2 oz e).mp ⟨o,ro,fun _ => Iff.rfl⟩)
    rcases ct_partner loc rz with rfl|⟨_,_,p,ez⟩
    · exact fun _ => Iff.rfl
    exact (lost ⟨_,_,sc_join p (rb_shift_back m),z,ez,oz⟩).elim
  intro t ot
  apply off t _ ot
  right
  rintro ⟨x,ex,tx⟩
  have still := rb_still_next sym (rb_still_next sym (rb_still_next sym fixed ot) tx)
    (sym _ _ ex)
  have law := ge_local sym (rb_shift_live sym sh) neq (ct_stationary sym neq sh loc still)
  apply ge_contact_moving sym neq sh law _ off still
  intro x
  obtain ⟨y,D,d,xy,al⟩ := turn x
  obtain ⟨T,t,inc⟩ := rb_saturate sym (rs_stationary sym neq (rb_shift_live sym sh) loc still d)
  exact ⟨_,_,t,inc _ _ xy,al⟩

theorem rs_zero (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o) : Origin Q o := by
  obtain ⟨f,_,q⟩ := sx_live (rb_shift_live sym sh) loc.1
  have same := (test f).resolve_left fun ⟨a,r,hit⟩ => q a r hit
  exact rs_origin sym neq sh loc rot fun a r hit => q a r ((same a r).mpr hit)

#print axioms rs_origin
#print axioms rs_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
