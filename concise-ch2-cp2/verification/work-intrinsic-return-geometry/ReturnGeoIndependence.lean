import ReturnGeoDatum
import ReturnGeoCounter
import ReturnGeoDirectedSign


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

theorem ge_diag_turns (ea : Q e a)
    (rot : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u b, D u e ∧ Radial Q e b ∧ Same Q e u b) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D := by
  intro x
  obtain ⟨y,D,d,xy,al,_⟩ := rot x
  exact ⟨y,D,⟨d.1,d.2.1,d.2.2.1⟩,xy,al,ge_diag ea d⟩

theorem ge_without_shift :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_axis Q e o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ∧
      (∀ x, Origin Q x ↔ x=o) ∧ ¬ rb_still Q e ∧ ¬ ge_shift Q e o ∧ ¬ ge_datum Q := by
  obtain ⟨X,Q,e,o,sym,loc,turn,neq,org,ee,_,move,_,_,_,bad,no⟩ := ge_counter_independent
  have ax := ge_preaxis ee loc (ge_prior sym ((org o).mpr rfl) (fun z => z e ee) loc)
  exact ⟨X,Q,e,o,sym,neq,ax,ge_diag_turns ee turn,org,move,
    fun sh => bad ((ge_shift_iff sym).mp sh).1,fun d => no (rr_equiv.mpr (ge_equiv.mp d))⟩

/-- Lift the independence test to the current single-point walk and
    crossing tests. Column twists need not preserve symmetry. -/
theorem ge_without_sym {J : X → X → Prop} (p : ge_direct_map Q J)
    (h : rb_constraints Q e o) (neq : e≠o)
    (sep : ∀ {a b}, SameRow Q a b → a=b)
    (test : ge_direct_test (ge_direct_twist Q J) e o)
    (hit : ge_direct_twist Q J e f) :
    let R := ge_direct_twist Q J
    ge_shift R e o ∧ ge_axis R e o ∧
      ∀ x, ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R e y ∧ ge_cross R e D D := by
  intro R
  obtain ⟨g,_⟩ := rr_previous h neq
  have live := rb_shift_live h.1 h.2.1
  have ne : ¬ Origin R e := fun z => z f hit
  refine ⟨?_,ge_preaxis hit test.2.1 ?_,ge_diag_turns hit test.2.2⟩
  · obtain ⟨M,a,m,ao,ae,oe,q⟩ := test.1
    refine ⟨M,a,m,ao,ae,oe,q,?_⟩
    intro x y xy
    rcases ge_contact_test g y with ⟨t,rt,yt⟩|same
    · obtain ⟨b,tb⟩ := p.1 t
      exact .inr ⟨b,(ge_direct_ray p).mpr ((p.2.2.2 tb e).mp rt),t,p.2.1 tb,yt⟩
    have so : Same R e y o := (ge_direct_same p).mpr same
    exact .inl (((m.compare ne xy ao).mpr so e (.inl rfl)).mpr ae)
  intro A B C D a b y z m n ea eb by' az
  obtain ⟨_,m'⟩ := ge_direct_back p sep m
  obtain ⟨_,n'⟩ := ge_direct_back p sep n
  exact (ge_direct_rows p).mpr (ge_prior h.1 g.2.1 live h.2.2.1 m' n' ea eb by' az)

#print axioms ge_diag_turns
#print axioms ge_without_shift
#print axioms ge_without_sym
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
