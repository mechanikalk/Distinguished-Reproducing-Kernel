import NativeFlowReport

/-! Attach the implications to every accepted level. Recover the
initial obligations using the report at the first level. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Axis
variable {n : Nat} {K : X → X → X → Prop} {S : X → X → Prop}
def FlowLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => FlowReport Q e f i)

def WithFlows (Q : X → X → Prop) (e f i : X) := Attach Q e f i (FlowLevels Q e f i)

theorem flowBook_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (FlowLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => flow_report h))).justified

theorem flowBook_iff (x : X) : WithFlows Q e f i x ↔ Checked Q e f i x :=
  ((flowBook_justified Q e f i).2.2.1 x).trans (checked_iff x).symm

theorem flowBook_original (frame : Axis.Frame Q e f i) {m : Nat} (key : Numeral Q e f m x)
    (lt : m<20) : WithFlows Q e f i x ↔ readings Q e f i m :=
  (flowBook_iff x).trans (checked_original frame key lt)

def FlowEvidence (Q : X → X → Prop) (e f i : X) :=
  FlowReport Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (fun _ => FlowReport Q e f i) k)) ∧
  Justified Q e f i (FlowLevels Q e f i)

theorem flowBook_read (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithFlows Q e f i x) : FlowEvidence Q e f i :=
  ⟨(out.2 n key).read.1,(out.2 n key).read.2,(family_closed.mp (out.2 n key)).2⟩

def FlowRuns (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := WithFlows Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  FlowEvidence Q e f i

theorem runFlows (frame : Axis.Frame Q e f i) (key : Numeral Q e f (levels Q e f i n).count y)
    (old : CompletedStep Q e f i t o x y) : FlowRuns Q e f i t o x y := by
  obtain ⟨ins,missing,⟨r,d,w,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (WithFlows Q e f i) d := (flowBook_justified Q e f i).2.2.2.1 d |>.mpr model
  have truth : Holds Q e f (WithFlows Q e f i) x :=
    fun z hit => ((flowBook_justified Q e f i).2.2.1 z).mpr (ins z hit)
  have out := accepted_output frame mdl truth target ok
  exact ⟨truth,missing,⟨r,d,w,k,s,c,add,m,mdl,target,script,ok,out⟩,flowBook_read key out⟩

def SupportedFlows (Q : X → X → Prop) (e f i : X) :=
  let V := WithFlows Q e f i
  Membership Q e f i ∧ ∃ t, Initial Q e f t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
    (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ FlowRuns Q e f i t o a b

theorem supported_flows : Three Q e f i ↔ SupportedFlows Q e f i := by
  constructor
  · intro h
    obtain ⟨t,table,g⟩ := (recover h).book
    obtain ⟨mem,sup,⟨x,hx⟩,_,unique,_⟩ := (fold_back table).mp g
    have support := (support_congr (flowBook_iff (Q:=Q) (e:=e) (f:=f) (i:=i)) (t:=t)).mpr sup
    have frame := from_pressure (pressure_iff.mpr h)
    obtain ⟨o,ho,steps⟩ := all_steps table g
    refine ⟨mem,t,table,support,⟨x,(flowBook_iff x).mpr hx⟩,
      (internal frame).recover t table _ support,
      fun W s ex y => (unique W s ex y).trans (flowBook_iff y).symm,o,ho,?_⟩
    intro n
    obtain ⟨a,b,p,key,old⟩ := steps n
    exact ⟨a,b,p,key,runFlows frame key old⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,all⟩
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := all 0
    exact ev.1.rows.inputs


def OrientedFlows (K : X → X → X → Prop) (S : X → X → Prop) :=
  let D := Observation.cubic K
  ∃ e f i, D.Candidate e f ∧ S e i ∧ (∀ x, S e x → x=i) ∧
    (∀ x y, S x y ↔ D.phase i x y) ∧ SupportedFlows D.edge e f i

theorem selected_flows (c : Observation.ReproducesKernel K) (S : X → X → Prop) :
    TableSelected K S ↔ OrientedFlows K S := by
  apply (Observation.table_recovery c S).trans
  constructor
  · rintro ⟨e,f,i,a,b,d,g,t⟩
    exact ⟨e,f,i,a,b,d,g,supported_flows.mp (supported_report.mpr t)⟩
  · rintro ⟨e,f,i,a,b,d,g,t⟩
    exact ⟨e,f,i,a,b,d,g,supported_report.mp (supported_flows.mpr t)⟩

theorem return_flows :
    Observation.ReproducesKernel K ↔
      Projective.Rebuilt K ∧ ∃ S, TableSelected K S ∧ OrientedFlows K S ∧
        ∃ e f i, SupportedFlows (KernelEdges K) e f i ∧
          ∀ x y z, K x y z ↔ Projective.kernel (KernelEdges K) e true x y z := by
  constructor
  · intro c
    obtain ⟨e,f,i,b⟩ := Observation.certified_iff.mp c.1
    have h : RealizesKernel (KernelEdges K) e f i K :=
      ⟨b.joint,fun x y z => (c.2 _ _ _).trans ((Observation.decoded_self b).kernel _ x y z)⟩
    have chosen := (h.selected _).mpr (selected_phase h.1)
    exact ⟨Projective.rebuild c,_,chosen,(selected_flows c _).mp chosen,e,f,i,
      supported_flows.mp h.1,fun x y z =>
        (h.2 x y z).trans (Projective.kernel_iff h.1 true x y z).symm⟩
  · rintro ⟨_,_,_,_,e,f,i,s,exactK⟩
    have h := supported_flows.mpr s
    exact Observation.recognize_kernel.mpr ⟨_,e,f,i,h,fun x y z =>
      (exactK _ _ _).trans (Projective.kernel_iff h true x y z)⟩

open Seed

theorem supported_flow_dual :
    Completed K ↔ ∃ e f i b, SupportedFlows (TableEdges K) e f i ∧ Recognized K e f i ∧
      (Pole K ↔ b=false) ∧ Agree K (Dual (TableEdges K) e b) := by
  constructor
  · intro c
    obtain ⟨e,f,i,b,h,out⟩ := complete_output c
    exact ⟨e,f,i,b,supported_flows.mp h,out⟩
  · rintro ⟨_,_,_,_,sup,_,_,a⟩
    exact (complete_of_dual (supported_flows.mpr sup) _ a).1

#print axioms supported_flow_dual
#print axioms flowBook_original
#print axioms supported_flows
#print axioms selected_flows
#print axioms return_flows
end Concise.NativeIncidenceDiagram.LocalBook.Profile
