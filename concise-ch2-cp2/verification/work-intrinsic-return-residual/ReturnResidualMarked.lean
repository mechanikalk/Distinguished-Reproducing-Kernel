import ReturnResidualTest
import ReturnResidualOrigin
import ReturnResidualTwo
import ReturnResidualUnit
import ReturnResidualRing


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

/-- Recover the full relation, including the unrestricted order
    tests. The chart is built before proving scalar commutation. -/
theorem rs_marked : rs_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o := by
  refine ⟨?_,fun h => rs_restrict h.1 h.2⟩
  rintro ⟨sym,neq,shift,h,common,turns⟩
  obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp shift
  have ne := rb_shift_live sym sh
  have loc := rs_first sym ne neq h
  have rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,al,_⟩ := turns x
    exact ⟨y,D,d,xy,al⟩
  have zero := rs_zero sym neq sh loc rot test
  have turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,al,w⟩ := turns x
    exact ⟨y,D,rs_probes sym zero ne loc rot h d w,xy,al⟩
  have step := rb_shift_step sym zero sh turn (rs_orbit sym zero ne loc)
  have resolve : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x :=
    fun x => (test x).imp id (fun same t rt v => zero t ((same t rt).mp v))
  obtain ⟨Y,R,G,E,F,O,d,sep,pin,de,dz,p,anc⟩ := rs_plane sym zero ne step turn resolve loc
  have axes := rs_orbit_map d de dz sep loc
  have two := rs_two_map d de dz sep (fun _ => rs_halves sym ne zero step h)
  have orders := rs_orders_map d (rs_orders sym zero ne loc rot common)
  have ab : Abelian R E F := by
    intro a b c m
    exact rs_abelian p (rs_polar p anc two)
      (fun x y => rs_unit_commute p anc axes sep orders x y) m
  have st : Start R E F O := start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr ab⟩)
  have sample := rs_sample p.origin p.unit axes two
  exact ir_iff.mpr ⟨pin,Y,R,G,E,F,O,d,sep,de,dz,st,(ex_chart st).mp sample⟩

theorem rs_contact : rs_input Q e o ↔ ct_input Q e o :=
  rs_marked.trans ct_marked.symm

theorem rs_unrestricted (h : rs_input Q e o) :
    ∀ M N, sc_pair Q M N → ge_cross Q e M N := by
  obtain ⟨g,c⟩ := rs_marked.mp h
  exact fun _ _ => rs_cross g c

theorem rs_binary :
    (∃ e o, rs_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) := by
  refine Iff.trans (b := ir_datum Q) ?_ dc_binary
  exact exists_congr fun _ => exists_congr fun _ => rs_marked

#print axioms rs_marked
#print axioms rs_contact
#print axioms rs_unrestricted
#print axioms rs_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
