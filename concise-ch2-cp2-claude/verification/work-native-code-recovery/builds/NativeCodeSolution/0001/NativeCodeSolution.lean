import NativeCodeReport
import NativeCodeBoundary

/-! Return the proof of the enlarged interpretation at every certificate.
Support is unique among inhabited supported interpretations of the given
table. Recognition of the two observation tables reuses this same test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

open Axis
variable {t j : X} {S : X → X → Prop} {n : Nat}

def LevelsReport (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => Report Q e f i)

def Expanded (Q : X → X → Prop) (e f i : X) := Attach Q e f i (LevelsReport Q e f i)

theorem expanded_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (LevelsReport Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => report h))).justified

theorem expanded_iff (x : X) : Expanded Q e f i x ↔ Checked Q e f i x :=
  ((expanded_justified Q e f i).2.2.1 x).trans (checked_iff x).symm

theorem expanded_original (frame : Axis.Frame Q e f i) {m : Nat} (key : Numeral Q e f m x)
    (lt : m<20) : Expanded Q e f i x ↔ readings Q e f i m :=
  (expanded_iff x).trans (checked_original frame key lt)

def Evidence (Q : X → X → Prop) (e f i : X) :=
  Report Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (fun _ => Report Q e f i) k)) ∧
  Justified Q e f i (LevelsReport Q e f i)

theorem expanded_read (key : Numeral Q e f (levels Q e f i n).count x)
    (out : Expanded Q e f i x) : Evidence Q e f i :=
  ⟨(out.2 n key).read.1,(out.2 n key).read.2,(family_closed.mp (out.2 n key)).2⟩

def Runs (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := Expanded Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  Evidence Q e f i

theorem run (frame : Axis.Frame Q e f i) (key : Numeral Q e f (levels Q e f i n).count y)
    (old : CompletedStep Q e f i t o x y) : Runs Q e f i t o x y := by
  obtain ⟨ins,missing,⟨r,d,w,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (Expanded Q e f i) d := (expanded_justified Q e f i).2.2.2.1 d |>.mpr model
  have truth : Holds Q e f (Expanded Q e f i) x :=
    fun z hit => ((expanded_justified Q e f i).2.2.1 z).mpr (ins z hit)
  have out := accepted_output frame mdl truth target ok
  exact ⟨truth,missing,⟨r,d,w,k,s,c,add,m,mdl,target,script,ok,out⟩,expanded_read key out⟩

def SupportedReport (Q : X → X → Prop) (e f i : X) :=
  let V := Expanded Q e f i
  Membership Q e f i ∧ ∃ t, Initial Q e f t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
    (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ Runs Q e f i t o a b

theorem supported_report : Three Q e f i ↔ SupportedReport Q e f i := by
  constructor
  · intro h
    obtain ⟨t,table,g⟩ := (recover h).book
    obtain ⟨mem,sup,⟨x,hx⟩,_,unique,_⟩ := (fold_back table).mp g
    have support := (support_congr (expanded_iff (Q:=Q) (e:=e) (f:=f) (i:=i)) (t:=t)).mpr sup
    have frame := from_pressure (pressure_iff.mpr h)
    obtain ⟨o,ho,steps⟩ := all_steps table g
    refine ⟨mem,t,table,support,⟨x,(expanded_iff x).mpr hx⟩,
      (internal frame).recover t table _ support,
      fun W s ex y => (unique W s ex y).trans (expanded_iff y).symm,o,ho,?_⟩
    intro n
    obtain ⟨a,b,p,key,old⟩ := steps n
    exact ⟨a,b,p,key,run frame key old⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,all⟩
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := all 0
    exact ev.1.recovered.inputs

theorem select_and_recover (available : ∃ i, Three Q e f i) :
    SelectedMotion Q e f S ↔ ∃ j, S e j ∧ (∀ x, S e x → x=j) ∧
      PresentsPhase Q e f j S ∧ SupportedReport Q e f j := by
  obtain ⟨_,h⟩ := available
  constructor
  · intro g
    obtain ⟨j,hj,mark,graph,one⟩ := g.read h
    exact ⟨j,mark,one,graph,supported_report.mp hj⟩
  · exact fun ⟨_,_,_,g,s⟩ => g.selected (supported_report.mpr s)

theorem kernel_certificate (K : X → X → X → Prop) :
    (∃ Q, RealizesKernel Q e f i K) ↔
      SupportedReport (KernelEdges K) e f i ∧
      ∀ x y z, K x y z ↔ Compact (KernelEdges K) e f x y z :=
  kernel_recognition.trans (and_congr
    ⟨fun r => supported_report.mp r.inputs,fun s => recover (supported_report.mpr s)⟩ Iff.rfl)

theorem measure_certificate (M : X → X → X → X → Prop) (d : AllDiagonals M) :
    (∃ Q, RealizesMeasures Q e f i M) ↔
      SupportedReport (MeasuredEdges M) e f i ∧ TripleDefinite (MeasuredEdges M) e f ∧
      ∀ x y q t, M x y q t ↔ Readings (MeasuredEdges M) e f x y q t :=
  (measure_recognition d).trans (and_congr
    ⟨fun r => supported_report.mp r.inputs,fun s => recover (supported_report.mpr s)⟩ Iff.rfl)

#print axioms supported_report
#print axioms select_and_recover
#print axioms kernel_certificate
#print axioms measure_certificate
end Concise.NativeIncidenceDiagram.LocalBook.Profile
