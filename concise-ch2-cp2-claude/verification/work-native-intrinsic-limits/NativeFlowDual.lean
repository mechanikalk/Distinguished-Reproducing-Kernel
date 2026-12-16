import NativeFlowSolution

/-! Equivalent tests on the entire signed comparison table and on
one of the compact measurement channels it generates. -/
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

open Projective (quadrance spread)
variable {A K : X → X → X → Prop}

/-- Strengthen the initial row test at the same frame by also
requiring closure of relation-valued sequences of probes. -/
def ClosedTable (K : X → X → X → Prop) :=
  Populated K ∧ (∀ o u e a, ConstantRow K o e → ConstantRow K u a → e=a) ∧
  (∀ o e, ConstantRow K o e → ∃ f i, Ready (TableEdges K) e f i) ∧
  Agree K (Recompute K)

theorem ClosedTable.initial (c : ClosedTable K) : InitialTable K := by
  obtain ⟨pop,one,ready,fixed⟩ := c
  refine ⟨pop,one,?_,fixed⟩
  intro o e g
  obtain ⟨f,i,r⟩ := ready o e g
  exact ⟨f,i,r.1⟩

theorem close_of_dual (r : Ready Q e f i) (b : Bool) (a : Agree K (Dual Q e b)) :
    ClosedTable K := by
  have h := r.1.inputs
  have p := panel_of_three h
  have s : Equivalent Q (TableEdges K) :=
    fun x y => (p.table_edges b x y).trans (a.table x y).symm
  obtain ⟨cl,pop,_⟩ := (complete_of_dual h b a).1
  refine ⟨pop,fun _ _ _ _ => cl.unique,?_,cl.fixed⟩
  intro o u g
  have eq := ((p.dual_constant b o u).mp ((a.row o u).mp g)).2
  exact ⟨f,i,eq.symm ▸ r.transfer s⟩

theorem ClosedTable.output (c : ClosedTable K) :
    ∃ e f i b, Ready (TableEdges K) e f i ∧ (Pole K ↔ b=false) ∧
      Agree K (Dual (TableEdges K) e b) := by
  have cl := c.initial.completed.1
  obtain ⟨⟨x,y,z,hit⟩,_,ready,fixed⟩ := c
  obtain ⟨o,e,b,row,ok,_⟩ := (fixed x y z).mp hit
  obtain ⟨f,i,r⟩ := ready o e row
  have p := panel_of_three r.1.inputs
  exact ⟨e,f,i,b,r,ok.1 (p.clean_unit (no_return r.1.inputs)),
    cl.replay row p b ok⟩

theorem single_channel :
    ClosedTable K ↔ ∃ A b, RecognizedChannel A ∧ Agree K (Signed A b) := by
  constructor
  · intro c
    obtain ⟨e,f,i,b,r,_,k⟩ := c.output
    have q : Channel (TableEdges K) e (quadrance (TableEdges K) e true) :=
      .inl (fun _ _ _ => Iff.rfl)
    obtain ⟨a,_,ar,_⟩ := one_table r q
    exact ⟨_,b,a,fun _ _ _ => (k _ _ _).trans (ar.signed b _ _ _).symm⟩
  · rintro ⟨A,b,a,k⟩
    obtain ⟨e,f,i,_,r,c⟩ := a
    obtain ⟨_,_,ar,_⟩ := one_table r c
    exact close_of_dual r b (fun _ _ _ => (k _ _ _).trans (ar.signed b _ _ _))

theorem ClosedTable.solution (c : ClosedTable K) :
    ∃ e f i b, let Q := TableEdges K
      Ready Q e f i ∧ SupportedFlows Q e f i ∧ (Pole K ↔ b=false) ∧
      Agree K (Dual Q e b) ∧ TripleDefinite Q e f ∧
      (∀ x, ¬ Q x x) ∧ Projective.CompleteReadings Q e ∧
      (∀ A, Channel Q e A → RecognizedChannel A ∧ Admitted A ∧
        Decodes Q e A ∧ Arithmetic Q e A ∧ Agree K (Signed A b) ∧
        SupportedFlows (Contact A) e f i ∧ TableLimits (Contact A) e f i ∧
        Recovery (Contact A) e f ∧ Filled (Rebuild A)) ∧
      (¬ Pole K → AllOrbits K ∧ MatchingSamples K ∧
        ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y) := by
  obtain ⟨e,f,i,b,r,tag,k⟩ := c.output
  have h := r.1.inputs
  have reach := r.reached
  obtain ⟨definite,clean,full,_⟩ := (flow_report h).complete reach
  refine ⟨e,f,i,b,r,supported_flows.mp h,tag,k,definite,clean,full,?_,?_⟩
  · intro A a
    obtain ⟨d,p,ar,recov,rows,l,filled,_⟩ := read_back h reach a
    exact ⟨recognition.mpr ⟨_,_,_,_,r,a⟩,⟨_,_,_,p⟩,d,ar,
      fun _ _ _ => (k _ _ _).trans (ar.signed b _ _ _).symm,
      supported_flows.mp rows.inputs,l.mp r.2,recov,filled⟩
  · intro compact
    have sign : b=true := by
      cases b
      · exact False.elim (compact (tag.mpr rfl))
      · rfl
    subst b
    have real : RealizesKernel (TableEdges K) e f i K :=
      ⟨h,fun _ _ _ => (k _ _ _).trans ((panel_of_three h).dual_iff true _ _ _)⟩
    obtain ⟨all,samples,_,exactly⟩ := motions real reach
    exact ⟨all,samples,exactly⟩

#print axioms single_channel
#print axioms ClosedTable.solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
