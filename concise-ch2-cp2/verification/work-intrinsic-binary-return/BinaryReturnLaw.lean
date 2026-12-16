import BinaryReturnHit
import BinaryReturnMove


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

/-- Strict return on a singleton forces participation, excludes
    immediate stasis and uses only the answers computed from Q. -/
def br_law (Q : X → X → Prop) (e f o : X) :=
  let A := br_table Q e f o
  Equivalent Q (Links A) ∧ (∀ x, (∃ y, A x x y) ∧ ¬ A x x x) ∧ rl_patch Q e f

theorem br_part (h : br_law Q e f o) (x : X) : ob_occurs (br_table Q e f o) x := by
  obtain ⟨y,xy⟩ := (h.2.1 x).1
  exact ⟨x,y,.inl xy⟩

theorem br_law_of (r : ReturnsAt K e f o) (s : Equivalent Q L) : br_law Q e f o := by
  have a : Agree K (br_table Q e f o) := fun x y z =>
    (br_read_of r x y z).trans (bn_move_table s.reverse e f o x y z)
  have edges : Equivalent (KernelEdges K) (KernelEdges (br_table Q e f o)) :=
    fun x y => exists_congr fun z => exists_congr fun w =>
      and_congr (a x y z) (forall_congr' fun t => a z t w)
  refine ⟨fun x y => (s x y).trans (or_congr (edges x y) (edges y x)),?_,
    (bn_move_patch s _ _).mpr (rl_patch_of r)⟩
  intro x
  obtain ⟨y,⟨m,hm,mm⟩,_⟩ := se_fresh r (Release.single x) ⟨x,rfl⟩
  change m=x at hm
  subst m
  exact ⟨⟨y,(a x x y).mp mm⟩,fun v => ob_strict (ob_start r.2 (pp_axis_of r)
    (fun t _ => r.rawOrient t) (px_many (px_cross_of_return r))) x ((a x x x).mpr v)⟩

theorem br_single (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i, Partner A f i ∧ ReturnsAt A e i o :=
  br_return (bn_move_table h.1 e f o) (br_part h) (h.2.1 e).2
    ((bn_move_once h.1 e o).mp one) ((bn_move_patch h.1 e f).mp h.2.2)

theorem br_once_of (h : br_law Q e f o) (rep : rl_round Q e o) : rl_once Q e o :=
  (bn_move_once h.1 e o).mpr (br_once ((bn_move_round h.1 e o).mp rep))

theorem br_select (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ i, Partner A f i ∧ pp_input A e i o := by
  obtain ⟨i,pi,r⟩ := br_single h (br_once_of h rep)
  exact ⟨i,pi,pp_exact.mpr ⟨r,(rl_history r).mp ((bn_move_round h.1 _ _).mp rep)⟩⟩

theorem br_solution (h : br_law Q e f o) (rep : rl_round Q e o) :
    cl_datum (br_table Q e f o) := by
  obtain ⟨i,_,v⟩ := br_select h rep
  exact cl_unmarked.mpr ⟨e,i,o,v⟩

/-- No table is quantified in the left-hand test. The actual
    computed table witnesses existence on the right. -/
theorem br_fixed :
    (∃ f, br_law Q e f o ∧ rl_round Q e o) ↔
      ∃ (A : X → X → X → Prop) (i : X), Equivalent Q (Links A) ∧ pp_input A e i o := by
  constructor
  · rintro ⟨f,h,rep⟩
    obtain ⟨i,_,v⟩ := br_select h rep
    exact ⟨_,i,h.1,v⟩
  rintro ⟨A,i,s,v⟩
  obtain ⟨r,hist⟩ := pp_exact.mp v
  exact ⟨i,br_law_of r s,(bn_move_round s _ _).mpr ((rl_history r).mpr hist)⟩

theorem br_plain :
    (∃ f, br_law Q e f o ∧ rl_once Q e o) ↔ ∃ i, Start Q e i o := by
  constructor
  · rintro ⟨f,h,one⟩
    obtain ⟨i,_,r⟩ := br_single h one
    have t : RealizesTable Q e i o (br_table Q e f o) :=
      ⟨r.datum,fun x y => (h.1 x y).trans (r.expand.edges x y)⟩
    exact ⟨i,(start_realizes.mp t).1⟩
  rintro ⟨i,t⟩
  have a := (start_iff.mp t).realizes
  have r := datum_returns_at a.1
  have s : Equivalent Q (Links (Build Q e i o)) :=
    fun x y => (a.2 x y).trans (r.expand.edges x y).symm
  exact ⟨i,br_law_of r s,(bn_move_once s e o).mpr (rl_once_of r)⟩

#print axioms br_law
#print axioms br_part
#print axioms br_law_of
#print axioms br_single
#print axioms br_once_of
#print axioms br_select
#print axioms br_solution
#print axioms br_fixed
#print axioms br_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
