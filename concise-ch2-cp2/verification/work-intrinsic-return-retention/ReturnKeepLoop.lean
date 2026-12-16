import ReturnKeepFixed
import ReturnKeepRaw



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


variable {L A B : X → X → X → Prop}


/-- Two successive replies reproduce the input incidence.
    The initial labels need not be preserved. -/
def kp_loop (K L A : X → X → X → Prop) :=
  FullReply K L ∧ FullReply L A ∧
    Equivalent (Links K) (Links L) ∧ Equivalent (Links L) (Links A)

/-- All replies after the first observation give the same comparison.
    Both signed kernels are determined, including their output names. -/
theorem kp_select (h : kp_loop K L A) :
    ∃ e f o, Start (Links K) e f o ∧ ConstantRow K o e ∧
      (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
      (∀ x y, ∃ z, L x y z ∧ ∀ t, L x y t → t=z) ∧
      ∀ B, FullReply L B → Agree B A ∧ ReturnsAt B e f o ∧ WholeComparison B ∧
        Agree B (Dual (Links K) e true) ∧
        Agree (sh_table B) (Dual (Links K) e false) ∧
        Partners B (sh_table B) e f o ∧
        (∀ a, dg_uniform B a ↔ a=e) ∧
        ∀ C, FullReply B C → Agree B C ∧ Expands B C := by
  obtain ⟨r,s,v,next⟩ := h
  obtain ⟨e,f,o,st,unit,row,total,all⟩ := kp_raw r s v next
  obtain ⟨d,u,_⟩ := sx_dual st
  refine ⟨e,f,o,st,unit,row,total,?_⟩
  intro B t
  have g := all B t
  have wb := (datum_full d.datum).congr (L:=B) (fun x y z => (g x y z).symm)
  have eq : Equivalent (KernelEdges B) (KernelEdges (Dual (Links K) e true)) := fun x y => g.edges x y
  have test := move_tests (dual_tests_start.mpr st)
    (show Equivalent (Links K) (KernelEdges B) from
      fun x y => ((sx_table st).2 x y).trans (eq x y).symm)
  have rb := datum_returns_at ((dual_tests_datum (K:=B)).mpr ⟨test,
    fun x y z => (g x y z).trans
      ((((sx_table st).2.dual e true x y z)).trans (eq.dual e true x y z).symm)⟩)
  exact ⟨fun x y z => (g x y z).trans (all A s x y z).symm,rb,wb,g,
    fun x y z => (sh_congr g x y z).trans ((sh_exact d x y z).trans (u.dual e false x y z).symm),
    sh_partner rb,dg_uniform_iff rb,fun _ y => ⟨MatchesAll.same wb y,expands wb (MatchesAll.same wb y)⟩⟩

theorem kp_returns (h : kp_loop K L A) : WholeComparison A := by
  obtain ⟨_,_,_,_,_,_,_,all⟩ := kp_select h
  exact (all _ h.2.1).2.2.1

theorem kp_shorten (h : kp_loop K L A) : FullReply L A ∧ WholeComparison A ∧
    Equivalent (Links K) (Links A) :=
  ⟨h.2.1,kp_returns h,fun x y => (h.2.2.1 x y).trans (h.2.2.2 x y)⟩

/-- Viewed only through incidence, two repetitions characterize the
    complete geometric base with existential marks. -/
theorem kp_geometry : (∃ e o, dg_base Q e o) ↔
    ∃ K L A, Equivalent Q (Links K) ∧ kp_loop K L A := by
  constructor
  · rintro ⟨e,o,base⟩
    obtain ⟨L,A,r,s,v,w⟩ := kp_repeat.mp base
    have start := kp_edges_back r v
    exact ⟨_,L,A,start,r,s,fun x y => (start x y).symm.trans (v x y),
      fun x y => (v x y).symm.trans (w x y)⟩
  rintro ⟨K,L,A,v,h⟩
  obtain ⟨e,f,o,st,_⟩ := kp_select h
  exact ⟨e,o,dg_start.mpr ⟨f,dual_tests_start.mp
    (move_tests (dual_tests_start.mpr st) v.reverse)⟩⟩

#print axioms kp_loop
#print axioms kp_select
#print axioms kp_returns
#print axioms kp_shorten
#print axioms kp_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
