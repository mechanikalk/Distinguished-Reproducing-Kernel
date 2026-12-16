import NativeBasisIndex
import NativeBasisCompile
import NativeBasisApproach

/-! An expression stream yields a graph of points. Liveness supplies a
state evolution emitting the points themselves. The two kinds of output
are kept separate so that converting between them requires no choice. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Numeral)
variable {X : Type} {Q : X → X → Prop} {e f i x : X}
variable {C : Nat → GaussianCode} {U : X → X → Prop} {V : Nat → X}

def Live (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∃ (Y : Type) (z : Y) (next : Y → Y) (emit : Y → X),
    ∀ j, Projective.Mark Q e j → ∀ x, U j x ↔
      ∃ y, Projective.RecGraph Q e z (fun _ a b => next a=b) j y ∧ emit y=x

def Run (Q : X → X → Prop) (e i : X) (U : X → X → Prop) (x : X) :=
  Flow.At Q e i U x ∧ Live Q e U

def Displays (Q : X → X → Prop) (e f : X) (V : Nat → X) (U : X → X → Prop) :=
  ∀ {n j}, Numeral Q e f n j → ∀ x, U j x ↔ V n=x

variable (h : Basic Q e f i)
include h

theorem trace_of_stream (C : Nat → GaussianCode) :
    ∃ U, Flow.Printed Q e i U ∧ Flow.Indexed Q e f i C U := by
  let read := fun n => Flow.toExpr (C n)
  let U := fun j x => ∃ y, Projective.RecGraph Q e 0
    (fun _ a b => Nat.succ a=b) j y ∧ (read y).Value Q e i x
  refine ⟨U,⟨Nat,0,Nat.succ,read,fun _ _ => Iff.rfl⟩,?_⟩
  intro n j key x
  have state := trace_iff h (next:=Nat.succ) (z:=0) (fun n => n) rfl (fun _ => rfl) key
  constructor
  · rintro ⟨y,t,v⟩
    have eq : y=n := (state y).mp t
    subst y
    exact (print_iff h _ _).mp v
  · exact fun enc => ⟨n,(state n).mpr rfl,(print_iff h _ _).mpr enc⟩

theorem stream_of_trace (pr : Flow.Printed Q e i U) :
    ∃ C, Flow.Indexed Q e f i C U := by
  obtain ⟨Y,z,next,read,out⟩ := pr
  let seq := Nat.rec (motive := fun _ => Y) z (fun _ a => next a)
  refine ⟨fun n => compile (read (seq n)),?_⟩
  intro n j key x
  have state := trace_iff h (next:=next) (z:=z) seq rfl (fun _ => rfl) key
  apply (out j x).trans
  apply Iff.trans _ (compile_iff h (read (seq n)) x).symm
  exact ⟨fun ⟨y,t,v⟩ => (state y).mp t ▸ v,fun v => ⟨seq n,(state _).mpr rfl,v⟩⟩

theorem live_iff : Live Q e U ↔ ∃ V, Displays Q e f V U := by
  constructor
  · rintro ⟨Y,z,next,emit,out⟩
    let seq := Nat.rec (motive := fun _ => Y) z (fun _ a => next a)
    refine ⟨fun n => emit (seq n),?_⟩
    intro n j key x
    have state := trace_iff h (next:=next) (z:=z) seq rfl (fun _ => rfl) key
    apply (out j ((mark_iff_numeral h _).mpr ⟨_,key⟩) x).trans
    exact ⟨fun ⟨y,t,v⟩ => (congrArg emit ((state y).mp t).symm).trans v,fun v => ⟨seq n,(state _).mpr rfl,v⟩⟩
  · rintro ⟨V,d⟩
    refine ⟨Nat,0,Nat.succ,V,?_⟩
    intro j mj x
    obtain ⟨n,key⟩ := (mark_iff_numeral h j).mp mj
    have state := trace_iff h (next:=Nat.succ) (z:=0) (fun n => n) rfl (fun _ => rfl) key
    apply (d key x).trans
    exact ⟨fun v => ⟨n,(state _).mpr rfl,v⟩,fun ⟨y,t,v⟩ => (congrArg V ((state y).mp t).symm).trans v⟩

theorem displays_iff (ind : Flow.Indexed Q e f i C U) :
    Displays Q e f V U ↔ Realizes Q e f i C V := by
  constructor
  · intro d n
    obtain ⟨j,key⟩ := h.number n
    exact (ind key _).mp ((d key _).mpr rfl)
  · intro v n j key x
    apply (ind key x).trans
    exact ⟨fun enc => view_single h (sound h (v n)) (sound h enc),fun eq => eq ▸ v n⟩

theorem printed_live (ind : Flow.Indexed Q e f i C U) (v : Realizes Q e f i C V) :
    Live Q e U :=
  (live_iff h).mpr ⟨V,(displays_iff h ind).mpr v⟩

theorem rapid_to_run (u : PointRapidTo Q e f i V x) :
    ∃ U, Run Q e i U x ∧ Displays Q e f V U := by
  obtain ⟨⟨C,v,fast⟩,lim⟩ := u
  obtain ⟨U,pr,ind⟩ := trace_of_stream h C
  exact ⟨U,⟨⟨pr,(fast_iff h ind).mpr fast,(end_iff h ind v x).mpr lim⟩,printed_live h ind v⟩,
    (displays_iff h ind).mpr v⟩

theorem run_to_rapid (u : Run Q e i U x) :
    ∃ V, PointRapidTo Q e f i V x ∧ Displays Q e f V U := by
  obtain ⟨⟨pr,fast,lim⟩,live⟩ := u
  obtain ⟨C,ind⟩ := stream_of_trace h pr
  obtain ⟨V,d⟩ := (live_iff h).mp live
  have v := (displays_iff h ind).mp d
  exact ⟨V,⟨⟨C,v,(fast_iff h ind).mp fast⟩,(end_iff h ind v x).mp lim⟩,d⟩

#print axioms Live
#print axioms Run
#print axioms Displays
#print axioms trace_of_stream
#print axioms stream_of_trace
#print axioms live_iff
#print axioms displays_iff
#print axioms printed_live
#print axioms rapid_to_run
#print axioms run_to_rapid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
