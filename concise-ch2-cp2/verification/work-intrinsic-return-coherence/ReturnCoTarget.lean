import ReturnCoRecord
import ReturnEdgeExamples

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- One specified target with no second trajectory or product comparison. -/
def co_target (Q : X → X → Prop) (e o a : X) :=
  a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ ∀ z, S z → Q z k → z=a

theorem co_target_iff (st : Start Q e f o) (ra : Radial Q e a) :
    co_target Q e o a ↔ ∃ t, Times Q e f t t a := by
  have p := st.1.spine
  have g := (lm_start_back st).2.1
  have base := pj_start.mpr ⟨f,st⟩
  have ang := (pj_angle base.1 base.2).1
  constructor
  · rintro (eq|⟨M,N,_,k,m,w,sa,ak,_⟩)
    · subst a
      exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
    obtain ⟨_,r,ea⟩ := co_trace m w
    obtain ⟨H,J,b,_,sq⟩ := er_square g (fun z => (ang z).mp) r sa (fun z => z k ak)
      ⟨a,ra,fun _ => Iff.rfl⟩ M N m
    obtain ⟨t,et,ta⟩ := (sq _ _).mp ea
    exact ⟨_,sc_product p b et ((p.aligned_axis _).mp (b.1.aligned et)) ta⟩
  rintro ⟨t,tt⟩
  have rt := (product_axes tt).1
  rcases pj_axis_of st t rt with eq|⟨⟨H,J,m,et⟩,_⟩
  · subst t
    exact .inl (p.incidence.rays.single tt (p.times_zero_left (zero_axis p.origin)))
  obtain ⟨z,tz⟩ := m.1.1 t
  obtain rfl := p.incidence.rays.single tt (sc_product p m et rt tz)
  obtain ⟨_,w,_,_,_,we⟩ := ((commute_presents p).mp (start_iff.mp st)).1
  obtain ⟨k,wk⟩ := (sc_double m).2.1.1 w
  have ak := ((sc_double m).2.2 (show Chain H H e a from ⟨t,et,tz⟩) wk).mp (p.symmetric we)
  have ea : Aligned Q e a := ⟨a,ra,fun _ => Iff.rfl⟩
  refine .inr ⟨H,J,sx_next Q (sx_quiet Q e),k,m,?_,(ang _).mpr ea,ak,?_⟩
  · exact fun _ first next => next _ _ _ (first _ et) tz
  exact fun z sz zk => er_project g ((ang z).mp sz) ea zk ak

/-- A successful single trial at the additive opposite of the unit
detects precisely the quarter-turn obstruction. -/
theorem co_negative (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    co_target (Links K) e o a ↔ ordered_cycle K := by
  have st := dual_tests_start.mp (links_tests r.datum)
  have ra := ((r.spine.incidence.projective_plus r.spine.moves _ _ _).mpr neg).2.1
  exact (co_target_iff st ra).trans ((dr_quarter r neg).2.2.symm.trans
    ((dr_quarter_cycle r neg).trans (cl_cycle r r.spine.unit)))

/-- One specified target and the temperature responses on a returned
chart suffice for the full process, including both transported readings. -/
theorem co_balance (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  have st := dual_tests_start.mp (links_tests r.datum)
  exact (co_single_iff st).symm.trans ((co_single_iff_roots st).trans
    ((script_sign_squares_iff r).symm.trans ((positive_cycle_iff r).trans
      (and_congr (co_negative r neg).symm Iff.rfl))))

#print axioms co_target
#print axioms co_target_iff
#print axioms co_negative
#print axioms co_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
