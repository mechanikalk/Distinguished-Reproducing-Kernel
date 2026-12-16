import ObservedRule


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

local notation "L" => Links K

/-- The local tests with only a single motion in place of the
    repeated motion condition. -/
def ob_plain (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ pp_axis K e o ∧ on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b

theorem ob_simple (h : ob_local K e f o) : ob_plain K e f o :=
  ⟨h.1,se_axis h.1 h.2.1,h.2.2⟩

theorem ob_plain_of (r : ReturnsAt K e f o) : ob_plain K e f o := by
  refine ⟨r.2,pp_axis_of r,on_vertical_of r,?_⟩
  intro x _
  obtain ⟨y,D,c,xy,ay⟩ := r.rawOrient x
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  refine ⟨a,b,four_aligned c.bridge.flip ae xy ay,?_⟩
  intro u _
  obtain ⟨z,zu⟩ := c.2.1 u
  refine ⟨⟨z,c.2.2 zu ae,c.2.2 zu bf⟩,?_⟩
  intro v
  obtain ⟨w,uw⟩ := c.1 u
  obtain ⟨l,vl⟩ := c.1 v
  exact ⟨w,l,⟨c.2.2 uw ae,c.2.2 uw bf⟩,⟨c.2.2 vl ae,c.2.2 vl bf⟩,c.bridge.edge uw vl⟩

theorem ob_frame_of (h : ob_plain K e f o) (part : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) : ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨g,ax,v,b⟩ := h
  obtain ⟨ho,_,ne⟩ := ob_unfreeze g ax (ob_active (part e)) sep
  exact ob_supported (ob_start g ax (on_single_near g ho (pp_cover ax) v b)
    ⟨e,o,ne⟩) part

theorem ob_ordinary :
    WholeComparison K ↔ (∀ x, ob_occurs K x) ∧ (¬ ∃ z, ob_flat K z) ∧
      ∃ e f o, ob_plain K e f o := by
  constructor
  · intro law
    obtain ⟨e,f,o,r⟩ := comparison_one.mp law
    exact ⟨ob_all r,ob_contrast r,e,f,o,ob_plain_of r⟩
  rintro ⟨part,sep,e,f,o,h⟩
  obtain ⟨_,_,r⟩ := ob_frame_of h part (fun bad => sep ⟨e,bad⟩)
  exact datum_full r.datum

/-- After recovering the transverse representative the exact difference
    is an incident reversal together with one admissible response at
    each point. The test can use any distinct first copy. -/
theorem ob_repeat (h : ob_plain K e f o) (part : ∀ x, ob_occurs K x)
    (sep : ¬ ob_flat K e) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o ∧
      (lg_repeat K e o ↔ cl_datum K) ∧
      (∀ y v, ¬ Origin L y → SameProbes L y y v y → ¬ SameRow L v y →
        (lg_repeat K e o ↔ st_turn K y v ∧
          ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e i x (n+n+1) (m+m) w)) := by
  obtain ⟨i,p,r⟩ := ob_frame_of h part sep
  have eq := (lg_history r).trans (cl_iff r).symm
  refine ⟨i,p,r,eq.trans ?_,?_⟩
  · exact ⟨fun full => cl_exact.mpr ⟨datum_full r.datum,full⟩,fun d => (cl_exact.mp d).2⟩
  intro y v ny sv fresh
  exact eq.trans ((st_test_iff r ny sv fresh).symm.trans (st_thermal r ny sv fresh))

#print axioms ob_plain
#print axioms ob_simple
#print axioms ob_plain_of
#print axioms ob_frame_of
#print axioms ob_ordinary
#print axioms ob_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
