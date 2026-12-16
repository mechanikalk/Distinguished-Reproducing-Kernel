import ReturnProjectivityTrial
import ReturnProjectivityPolar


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
variable {s n g : X}

/-- All three clauses concern only an incidence relation and motions.
    The upper and lower bounds quantify over the same class of actions. -/
def pj_law (Q : X → X → Prop) (e o : X) :=
  pj_base Q e o ∧ pj_bound Q ∧ pj_one Q

theorem pj_solution : pj_law Q e o ↔ ∃ K, po_keep Q e o K := by
  constructor
  · rintro ⟨base,bound,one⟩
    obtain ⟨K,h⟩ := pj_cell.mp ⟨base,bound⟩
    obtain ⟨trial,three⟩ := pj_cell_iff.mp h
    exact ⟨K,pj_accept.mpr ⟨trial,three,one⟩⟩
  rintro ⟨K,h⟩
  obtain ⟨b,t⟩ := pj_cell.mpr ⟨K,(fj_star_iff.mp h).1⟩
  exact ⟨b,t,(pj_accept.mp h).2.2⟩

theorem pj_return : pj_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M :=
  pj_solution.trans ((exists_congr fun _ => po_keep_iff).trans po_trial_iff)

theorem pj_unmarked : (∃ e o, pj_law Q e o) ↔ Thin Q ∧ uf_datum Q := by
  constructor
  · rintro ⟨e,o,h⟩
    obtain ⟨thin,M,g⟩ := pj_return.mp h
    exact ⟨thin,uf_return.mpr ⟨e,o,M,g⟩⟩
  rintro ⟨thin,ok⟩
  obtain ⟨e,o,M,g⟩ := uf_return.mp ok
  exact ⟨e,o,pj_return.mpr ⟨thin,M,g⟩⟩

/-- Both signs and every sole unit reading are forced even before
    the lower bound on the number of fixed directions. -/
theorem pj_formulas (g : pj_base Q e o) (b : pj_bound Q) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Equivalent Q (Links K) ∧ WholeComparison K ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) := by
  obtain ⟨T,cell⟩ := pj_cell.mp ⟨g,b⟩
  have d := (fj_answers cell).2.1
  refine ⟨⟨T,(fj_answers cell).1.1⟩,?_⟩
  intro K r
  obtain ⟨k,w,un,neg⟩ := kp_every_accepted d r
  exact ⟨kp_seen k,w,un,kp_every d r,neg⟩

/-- A candidate passes precisely when both signed formulas agree
    on every input and output. -/
theorem pj_select (h : pj_law Q e o) :
    uf_reply Q e o K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  obtain ⟨_,_,g⟩ := pj_return.mp h
  exact uf_test g

/-- For every reply the two bounds give the full finite extension
    law. No finite stage or measurement is an input to pj_law. -/
theorem pj_growth (h : pj_law Q e o) (r : FullReply (kp_seed Q e o) K) :
    po_keep Q e o K ∧ dr_law K ∧
    (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
    (∀ M N, pj_pair Q M N ↔ dr_pair K M N) ∧
    (∀ M N, pj_pair Q M N ↔ dr_pair (sh_table K) M N) := by
  obtain ⟨base,bound,one⟩ := h
  have d := dg_start.mpr (pj_start.mp ⟨base,bound⟩)
  obtain ⟨k,w,_⟩ := kp_every_accepted d r
  have cell := fj_cell_back k w
  obtain ⟨_,t⟩ := fj_witness k w
  have keep := pj_accept.mpr ⟨(pj_cell_iff.mp cell).1,pj_bound_three bound,one⟩
  have law := (dr_joint cell).1.mpr ((pj_motion cell).2.1.mp one)
  have corr (M N) : pj_pair Q M N ↔ dr_pair K M N :=
    (pj_pair_change (kp_seen k)).trans (pj_kernel_pair t)
  exact ⟨keep,law,(po_keep_iff.mp keep).2.2.2,corr,
    fun M N => (corr M N).trans (dr_partners (sh_partner t))⟩

#print axioms pj_law
#print axioms pj_solution
#print axioms pj_return
#print axioms pj_unmarked
#print axioms pj_formulas
#print axioms pj_select
#print axioms pj_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
