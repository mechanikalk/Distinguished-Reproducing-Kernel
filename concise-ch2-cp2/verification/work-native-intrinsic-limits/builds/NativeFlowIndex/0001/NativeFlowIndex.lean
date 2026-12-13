import NativeFlowExpr

/-! The order on marks and the recursive readings of expressions have
exact descriptions on numeral inputs. Neither conversion selects a
stream of representative points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Numeral)
variable {X : Type} {Q : X → X → Prop} {e f i j r : X} {n m : Nat}
variable {U : X → X → Prop}

def Later (Q : X → X → Prop) (e j r : X) :=
  ∃ k, Projective.Mark Q e k ∧ Projective.plus Q e j k r

def Printed (Q : X → X → Prop) (e i : X) (U : X → X → Prop) :=
  ∃ (Y : Type) (z : Y) (next : Y → Y) (read : Y → Expr),
    ∀ j x, U j x ↔ ∃ y, Projective.RecGraph Q e z (fun _ a b => next a=b) j y ∧
      (read y).Value Q e i x

def Indexed (Q : X → X → Prop) (e f i : X) (C : Nat → GaussianCode) (U : X → X → Prop) :=
  ∀ {n j}, Numeral Q e f n j → ∀ x, U j x ↔ PointEncoded Q e f i (C n) x

variable (h : Three Q e f i)
include h

theorem mark_iff_numeral (x : X) :
    Projective.Mark Q e x ↔ ∃ n, Numeral Q e f n x :=
  (Projective.mark_iff h x).trans
    ⟨Axis.Mark.numeral,fun ⟨_,key⟩ => Axis.Mark.of_numeral key⟩

theorem later_iff (keyA : Numeral Q e f n j) (keyB : Numeral Q e f m r) :
    Later Q e j r ↔ n ≤ m := by
  have frame := Axis.from_pressure (pressure_iff.mpr h)
  constructor
  · rintro ⟨k,mk,add⟩
    obtain ⟨d,kd⟩ := (mark_iff_numeral h _).mp mk
    obtain ⟨t,kt,sum⟩ := PairReading.numeral_add h keyA kd
    obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
    have eq := h.ground.2.moves.single ho sum ((projective_plus h _ _ _).mp add)
    exact (Axis.numeral_iff frame kt keyB).mp eq ▸ Nat.le_add_right n d
  · intro le
    obtain ⟨d,dm⟩ := Root.gap le
    obtain ⟨k,kd⟩ := CodeDraw.number h d
    obtain ⟨t,kt,sum⟩ := PairReading.numeral_add h keyA kd
    have eq := (Axis.numeral_iff frame kt keyB).mpr dm.symm
    exact ⟨k,(mark_iff_numeral h _).mpr ⟨_,kd⟩,(projective_plus h _ _ _).mpr (eq ▸ sum)⟩

theorem trace_iff {Y : Type} {z : Y} {next : Y → Y} (seq : Nat → Y)
    (first : seq 0=z) (step : ∀ n, next (seq n)=seq n.succ)
    (key : Numeral Q e f n j) (y : Y) :
    Projective.RecGraph Q e z (fun _ a b => next a=b) j y ↔ y=seq n := by
  constructor
  · intro g
    have known := g.induction (fun a b => ∃ k, Numeral Q e f k a ∧ b=seq k)
      (fun _ o => ⟨0,o,first.symm⟩) (by
        rintro a b u v _ ⟨k,kn,rfl⟩ inc act
        exact ⟨k.succ,⟨a,kn,(projective_plus h _ _ _).mp inc⟩,act.symm.trans (step k)⟩)
    obtain ⟨k,kn,eq⟩ := known
    have frame := Axis.from_pressure (pressure_iff.mpr h)
    exact (Axis.numeral_iff frame kn key).mp rfl ▸ eq
  · rintro rfl
    refine Nat.rec (motive := fun k => ∀ {a}, Numeral Q e f k a →
      Projective.RecGraph Q e z (fun _ b c => next b=c) a (seq k)) ?_ ?_ n key
    · intro a ho
      rw [first]
      exact Projective.RecGraph.zero ho
    · rintro k ih b ⟨a,kn,inc⟩
      exact (ih kn).next ((projective_plus h _ _ _).mpr inc) (step k)

theorem trace_of_stream (C : Nat → GaussianCode) :
    ∃ U, Printed Q e i U ∧ Indexed Q e f i C U := by
  let read := fun n => toExpr (C n)
  let U := fun j x => ∃ y, Projective.RecGraph Q e 0
    (fun _ a b => Nat.succ a=b) j y ∧ (read y).Value Q e i x
  refine ⟨U,⟨Nat,0,Nat.succ,read,fun _ _ => Iff.rfl⟩,?_⟩
  intro n j key x
  have state := trace_iff h (next:=Nat.succ) (z:=0) (fun n => n) rfl (fun _ => rfl) key
  constructor
  · rintro ⟨y,t,v⟩
    have eq : y=n := (state y).mp t
    subst y
    exact (toExpr_iff h _ _).mp v
  · exact fun enc => ⟨n,(state n).mpr rfl,(toExpr_iff h _ _).mpr enc⟩

theorem stream_of_trace (pr : Printed Q e i U) :
    ∃ C, Indexed Q e f i C U := by
  obtain ⟨Y,z,next,read,out⟩ := pr
  let seq := Nat.rec (motive := fun _ => Y) z (fun _ a => next a)
  refine ⟨fun n => toCode h (read (seq n)),?_⟩
  intro n j key x
  have state := trace_iff h (next:=next) (z:=z) seq rfl (fun _ => rfl) key
  apply (out j x).trans
  apply Iff.trans _ (toCode_iff h (read (seq n)) x).symm
  exact ⟨fun ⟨y,t,v⟩ => (state y).mp t ▸ v,fun v => ⟨seq n,(state _).mpr rfl,v⟩⟩

#print axioms Later
#print axioms Printed
#print axioms Indexed
#print axioms mark_iff_numeral
#print axioms later_iff
#print axioms trace_iff
#print axioms trace_of_stream
#print axioms stream_of_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
