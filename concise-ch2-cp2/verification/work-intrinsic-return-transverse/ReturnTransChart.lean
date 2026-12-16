import ReturnTransGlobal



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


/-- The reference direction returns. Each radial target can be read
    in every paired frame. No second direction or chart is supplied. -/
def tr_chart (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ tr_step Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    sx_return Q e ∧ sc_read Q e o (fun D => D)

/-- The shift witnessed in the input works for every transverse
    choice, even before choosing the auxiliary direction. -/
theorem tr_chart_all (g : tr_chart Q e o M) (nk : ¬ Origin Q k)
    (ek : sx_quiet Q e k) : Slide Q k M := by
  obtain ⟨sym,_,zero,step,turn,r,read⟩ := g
  have ne := tr_live sym zero step
  have ax := sc_run_axis sym (sx_graph sym zero ne) zero ne (sc_first Q e) read
  exact tr_all sym zero step turn ax r nk ek

/-- Recover the chart using the observed shift and the return laws. -/
theorem tr_start (g : tr_chart Q e o M) : ∃ i, Start Q e i o := by
  obtain ⟨sym,thin,zero,step,turn,r,read⟩ := id g
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) read
  have rot := sc_position s turn
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have reach := sc_reach sym zero ne (tr_previous sym zero step turn ax r)
    r s ax (sc_orient s rot) (tr_resolve sym zero step) nf ef
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  obtain ⟨i,p,unit⟩ := sc_spine sym zero thin s ax rot (tr_chart_all g nf ef)
    step.2.1 ao ae reach
  exact ⟨i,start_iff.mpr ((commute_presents p).mpr
    ⟨unit,(commute_abelian p).mpr (sc_first_abelian p read)⟩)⟩

theorem tr_chart_of (st : Start Q e f o) : ∃ M, tr_chart Q e o M := by
  obtain ⟨thin,g⟩ := ir_relax.mp (sc_base_of st)
  obtain ⟨sym,zero,sh,turn,_⟩ := id g
  have ne := sc_live sym sh
  have read := sc_first_of st
  have ax := sc_run_axis sym (sx_graph sym zero ne) zero ne (sc_first Q e) read
  obtain ⟨M,step⟩ := tr_extract g ax (sx_return_of st)
  exact ⟨M,sym,thin,zero,step,turn,sx_return_of st,read⟩

theorem tr_chart_iff : (∃ M, tr_chart Q e o M) ↔ dg_base Q e o :=
  Iff.trans ⟨fun ⟨_,g⟩ => tr_start g,fun ⟨_,st⟩ => tr_chart_of st⟩ dg_start.symm

#print axioms tr_chart
#print axioms tr_chart_all
#print axioms tr_start
#print axioms tr_chart_of
#print axioms tr_chart_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
