import ReturnForcedGap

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


variable {L : X → X → X → Prop}

/-- Test two consecutive applications of the same paired motion
    from the reference. No other frame, angular walk, scalar
    operation or turned comparison appears in this test. -/
def fj_twice (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ P R b, sc_pair Q P R ∧ P e b ∧ P b a

theorem fj_twice_of (g : gr_base Q e o M) : fj_twice Q e o := by
  intro a ra
  rcases uf_square g a a ra ra with eq|eq|⟨P,R,_,_,b,_,_,d,_,_,_,eb,ba,_⟩
  · exact .inl eq
  · exact .inl eq
  exact .inr ⟨P,R,b,d,eb,ba⟩

/-- With a single successful finite cell all angular walks can be
    replaced by this two-step check. -/
theorem fj_walk (h : fj_cell Q e o L) (two : fj_twice Q e o) : ge_axis Q e o := by
  obtain ⟨f,st⟩ := dg_start.mp (fj_answers h).2.1
  have p := (sx_table st).spine
  obtain ⟨T,t⟩ := tr_chart_of st
  obtain ⟨_,cross⟩ := ex_order.mp t
  intro a ra
  rcases two a ra with eq|⟨P,R,b,d,eb,ba⟩
  · exact .inl eq
  have na : ¬ Origin Q a :=
    fun z => p.unit ((sc_origin d eb).mpr ((sc_origin d ba).mpr z))
  refine .inr ⟨P,R,sx_next Q (sx_quiet Q e),d,cross P R d,
    fun _ begin' step => step _ _ _ (begin' _ eb) ba,
    (sn_cycle st e a p.unit).mpr ⟨a,ra,fun _ => Iff.rfl⟩,?_⟩
  intro x hx
  exact (p.pencil ra na x).mpr ((p.aligned_axis x).mp ((sn_cycle st e x p.unit).mp hx))

theorem fj_walk_suffices (h : fj_cell Q e o L) (loc : ge_axis Q e o) :
    ∃ M, gr_return Q e o M := by
  obtain ⟨M,t⟩ := tr_chart_iff.mpr (fj_answers h).2.1
  obtain ⟨sym,_,zero,step,rot,_⟩ := id t
  obtain ⟨u,_,ue⟩ := tr_calibrate zero step
  refine ⟨M,gr_exact.mpr ⟨sym,step,loc,?_⟩⟩
  intro x
  obtain ⟨y,D,d,xy,ay⟩ := rot x
  obtain ⟨T,w,inc⟩ := rb_saturate sym d
  exact ⟨y,T,⟨w.1,w.2.1,w.2.2.1⟩,inc _ _ xy,ay,ge_cross_of sym ue w⟩

theorem fj_repeat (h : fj_cell Q e o L) :
    (fj_datum Q ↔ fj_twice Q e o) ∧ (fj_twice Q e o ↔ ge_axis Q e o) ∧
    (cl_star L e ↔ fj_twice Q e o) ∧
    (fj_twice Q e o ↔ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) := by
  obtain ⟨a,b,c⟩ := fj_gap h
  have w : fj_twice Q e o ↔ ge_axis Q e o :=
    ⟨fj_walk h,fun l => by obtain ⟨_,k⟩ := fj_walk_suffices h l; exact fj_twice_of k.1⟩
  have law : po_keep Q e o L ↔ fj_twice Q e o := by
    constructor
    · intro s
      obtain ⟨_,⟨_,k⟩,_⟩ := po_trial_return (po_keep_iff.mp s)
      exact fj_twice_of k.1
    intro s
    obtain ⟨_,k⟩ := fj_walk_suffices h (w.mp s)
    exact b.mp (a.mp (fj_equiv.mpr ⟨_,_,_,k.1⟩))
  exact ⟨a.trans (b.trans law),w,b.trans law,law.symm.trans c⟩

#print axioms fj_twice
#print axioms fj_twice_of
#print axioms fj_walk
#print axioms fj_walk_suffices
#print axioms fj_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
