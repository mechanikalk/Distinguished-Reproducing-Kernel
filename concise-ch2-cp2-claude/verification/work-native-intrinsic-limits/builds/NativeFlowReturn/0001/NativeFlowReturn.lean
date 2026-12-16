import NativeFlowArithmetic
import NativeFlowTransport
import NativeFlowSliceBack
import NativeFlowBridge
import NativeFlowSample

/-! Recover the joint constraints, including the graph limit test,
on the contacts reconstructed from either compact measurement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (metric quadrance spread)
variable {A K : X → X → X → Prop}

def Ready (Q : X → X → Prop) (e f i : X) :=
  InitialRows Q e f i ∧ TableLimits Q e f i

def RecognizedChannel (A : X → X → X → Prop) :=
  ∃ e f i, UnitMark A e ∧ Ready (Contact A) e f i ∧ Channel (Contact A) e A

theorem ready_iff : Ready Q e f i ↔ Three Q e f i ∧ GraphClosed Q e i := by
  exact ⟨fun ⟨r,l⟩ => ⟨r.inputs,l.graph (panel_of_three r.inputs)⟩,
    fun ⟨h,g⟩ => ⟨initial_rows.mpr h,(table_iff h).mpr g⟩⟩

theorem Ready.reached (r : Ready Q e f i) : ReachedStep Q e f i :=
  ((graph_iff r.1.inputs).mp (ready_iff.mp r).2).reached r.1.inputs

theorem Ready.transfer (r : Ready Q e f i) (s : Equivalent Q P) : Ready P e f i :=
  ready_iff.mpr ⟨transfer_three r.1.inputs s,(graph_transfer s e i).mp (ready_iff.mp r).2⟩

theorem Channel.transfer (a : Channel Q e A) (s : Equivalent Q P) : Channel P e A :=
  a.elim (fun h => .inl (fun x y z => (h _ _ _).trans
    (exists_congr fun t => s.metric e true x y z t)))
    (fun h => .inr (fun x y z => (h _ _ _).trans (exists_congr fun q => s.metric e true x y q z)))

theorem read_back (h : Three Q e f i) (reach : ReachedStep Q e f i) (a : Channel Q e A) :
    Decodes Q e A ∧ Fragment A e f i ∧ Arithmetic Q e A ∧
    Recovery (Contact A) e f ∧ InitialRows (Contact A) e f i ∧
    (TableLimits Q e f i ↔ TableLimits (Contact A) e f i) ∧
    Filled (Rebuild A) ∧ (∀ x y q t, Fill (Rebuild A) x y q t ↔ Rebuild A x y q t) := by
  obtain ⟨d,p,_⟩ := channel_recovery h reach a
  have j := transfer_three h d.contact
  exact ⟨d,p,arithmetic d.contact d.unit,p.panel.recover,initial_rows.mpr j,
    (table_iff h).trans ((graph_transfer d.contact e i).trans (table_iff j).symm),p.filled,p.fixed⟩

theorem recognition : RecognizedChannel A ↔ ∃ Q e f i, Ready Q e f i ∧ Channel Q e A := by
  refine ⟨fun ⟨_,_,_,_,r,a⟩ => ⟨_,_,_,_,r,a⟩,?_⟩
  rintro ⟨_,_,_,_,r,a⟩
  have d := (channel_recovery r.1.inputs r.reached a).1
  exact ⟨_,_,_,(d.unit _).mpr rfl,r.transfer d.contact,a.transfer d.contact⟩

theorem RecognizedChannel.admitted (s : RecognizedChannel A) : Admitted A := by
  obtain ⟨e,f,i,_,r,a⟩ := s
  exact ⟨e,f,i,(channel_recovery r.1.inputs r.reached a).2.1⟩

theorem motions (g : RealizesKernel Q e f i K) (reach : ReachedStep Q e f i) :
    AllOrbits K ∧ MatchingSamples K ∧ MarkedOrbits K ∧
    ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y := by
  have all := (reach_iff g).mpr reach
  have marks := mark_norms g.1 ((reached_step_iff g.1).mp reach)
  exact ⟨all,(samples_all g).mpr all,(marked_iff g).mpr marks,exact_orbits g marks⟩

theorem one_table (r : Ready Q e f i) (a : Channel Q e A) :
    RecognizedChannel A ∧ Ready (Contact A) e f i ∧ Arithmetic Q e A ∧
    Recovery (Contact A) e f ∧ (∀ b, Completed (Signed A b) ∧ (Pole (Signed A b) ↔ b=false)) ∧
    (∀ b, Ready (TableEdges (Signed A b)) e f i) ∧
    AllOrbits (Signed A true) ∧ TripleDefinite (Contact A) e f := by
  have h := r.1.inputs
  have p := panel_of_three h
  obtain ⟨d,_,ar,recov,_⟩ := read_back h r.reached a
  have next := r.transfer d.contact
  have kernel : RealizesKernel Q e f i (Signed A true) :=
    ⟨h,fun _ _ _ => (ar.signed true _ _ _).trans (p.dual_iff true _ _ _)⟩
  exact ⟨recognition.mpr ⟨_,_,_,_,r,a⟩,next,ar,recov,fun b => complete_of_dual h b (ar.signed b),
    fun b => r.transfer (fun x y => (p.table_edges b x y).trans ((ar.signed b).table x y).symm),
    (motions kernel r.reached).1,reached_definite next.1.inputs next.reached⟩

#print axioms Ready.reached
#print axioms read_back
#print axioms recognition
#print axioms motions
#print axioms one_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
