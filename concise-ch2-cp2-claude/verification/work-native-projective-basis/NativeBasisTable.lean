import NativeBasisArithmetic
import NativeBasisSparse

/-! Exact reproduction of a signed table and recognition from one
compact measurement, keeping the two limit conditions separate. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Flow (Contact Channel Arithmetic UnitMark Decodes Signed)
open Projective (quadrance spread)
variable {A K : X → X → X → Prop}


def Checks (T : (X → X → Prop) → X → X → X → Prop) (K : X → X → X → Prop) :=
  Populated K ∧ (∀ o u e a, ConstantRow K o e → ConstantRow K u a → e=a) ∧
  (∀ o e, ConstantRow K o e → ∃ f i, T (TableEdges K) e f i) ∧
  Agree K (Recompute K)

def Table (K : X → X → X → Prop) := Checks Intrinsic K
def FullTable (K : X → X → X → Prop) := Checks Full K

def CenteredTable (K : X → X → X → Prop) :=
  Table K ∧ ∀ o e, ConstantRow K o e → Centered (TableEdges K) e

def ProjectiveTable (K : X → X → X → Prop) :=
  ∃ e f i, Recognized K e f i ∧ Centered (TableEdges K) e

theorem checks_iff {T U : (X → X → Prop) → X → X → X → Prop}
    (test : ∀ Q e f i, T Q e f i ↔ U Q e f i) : Checks T K ↔ Checks U K :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_congr' fun _ => forall_congr' fun e => imp_congr Iff.rfl
      (exists_congr fun f => exists_congr fun i => test _ e f i)) Iff.rfl))

theorem table_iff : Table K ↔ InitialTable K :=
  checks_iff (fun _ _ _ _ => rows_iff)

theorem whole_iff : FullTable K ↔ Flow.ClosedTable K :=
  checks_iff (fun _ _ _ _ => full_iff)

theorem ProjectiveTable.bootstrap (k : ProjectiveTable K) :
    ∃ e f i b, let Q := TableEdges K
      Geometric Q e f i ∧ Bootstrap Q e f ∧ Agree K (Recompute K) ∧
      Agree K (Kernel (Projective.metric Q e true) b) := by
  obtain ⟨e,f,i,a,c⟩ := k
  obtain ⟨b,sign⟩ := a.sign
  have solution := Basis.bootstrap a.geometry c
  exact ⟨e,f,i,b,a.geometry,solution,a.again,
    fun x y z => (a.replay b sign x y z).trans (solution.decoded.dual b x y z).symm⟩

theorem Table.output (k : Table K) :
    ∃ e f i b, let Q := TableEdges K
      Intrinsic Q e f i ∧ Recognized K e f i ∧ (Pole K ↔ b=false) ∧
      Agree K (Dual Q e b) := by
  obtain ⟨⟨x,y,z,hit⟩,unique,test,fixed⟩ := k
  have cl : Closed K := by
    refine ⟨unique _ _ _ _,?_,fixed⟩
    intro o e row
    obtain ⟨_,_,c⟩ := test o e row
    exact ⟨_,_,c.geometry⟩
  obtain ⟨o,e,b,row,tag,_⟩ := (fixed x y z).mp hit
  obtain ⟨f,i,c⟩ := test o e row
  have p := c.basic.panel
  have recK : Recognized K e f i :=
    ⟨fun a => ⟨fun ⟨_,d⟩ => cl.unique d row,fun eq => ⟨o,eq.symm ▸ row⟩⟩,
      c.geometry,⟨b,tag⟩,cl.replay row p⟩
  exact ⟨e,f,i,b,c,recK,tag.1 (p.clean_unit c.basic.fresh),recK.replay b tag⟩

theorem CenteredTable.output (k : CenteredTable K) :
    ∃ e f i b, let Q := TableEdges K
      Intrinsic Q e f i ∧ Centered Q e ∧ Recognized K e f i ∧ (Pole K ↔ b=false) ∧
      Agree K (Dual Q e b) := by
  obtain ⟨e,f,i,b,h,a,t,d⟩ := Table.output k.1
  obtain ⟨o,row⟩ := (a.unit e).mpr rfl
  exact ⟨e,f,i,b,h,k.2 o e row,a,t,d⟩

theorem CenteredTable.projective (k : CenteredTable K) : ProjectiveTable K := by
  obtain ⟨_,_,_,_,_,c,a,_⟩ := k.output
  exact ⟨_,_,_,a,c⟩

theorem FullTable.centered (k : FullTable K) : CenteredTable K := by
  have j := whole_iff.mp k
  refine ⟨table_iff.mpr j.initial,?_⟩
  intro o e row
  obtain ⟨_,_,r⟩ := j.2.2.1 o e row
  exact (centered_reached r.1.inputs).mpr r.reached

theorem centered_dual (h : Three Q e f i) (r : ReachedStep Q e f i)
    (b : Bool) (a : Agree K (Dual Q e b)) : CenteredTable K := by
  have p := panel_of_three h
  have s : Equivalent Q (TableEdges K) :=
    fun x y => (p.table_edges b x y).trans (a.table x y).symm
  refine ⟨table_iff.mpr (initial_table.mpr (complete_of_dual h b a).1),?_⟩
  intro o u row
  obtain rfl := ((recognize p a).unit u).mp ⟨o,row⟩
  exact (centered_reached (transfer_three h s)).mpr ((transfer_reached h s).mp r)

theorem signed_of_reading (m : Measured Q e f i o A) (b : Bool)
    (eq : Agree K (Flow.Signed A b)) : CenteredTable K := by
  have d := (Flow.channel_recovery m.inputs m.reached m.channel).1
  have ar := Flow.arithmetic d.contact d.unit
  exact centered_dual m.inputs m.reached b
    (fun x y z => (eq x y z).trans (ar.signed b x y z))

theorem single_channel : CenteredTable K ↔
    ∃ A b, RecognizedReading A ∧ Agree K (Flow.Signed A b) := by
  constructor
  · intro k
    obtain ⟨e,f,i,b,t,c,_,_,d⟩ := k.output
    have h := t.inputs
    have r := (centered_reached h).mp c
    have q := quad (TableEdges K) e
    have v := (Flow.channel_recovery h r q).1
    have ar := Flow.arithmetic v.contact v.unit
    exact ⟨_,b,recognition.mpr ⟨_,_,_,_,h,r,q⟩,
      fun x y z => (d _ _ _).trans (ar.signed b x y z).symm⟩
  · rintro ⟨A,b,⟨_,_,_,_,m⟩,eq⟩
    exact signed_of_reading m b eq

#print axioms table_iff
#print axioms whole_iff
#print axioms ProjectiveTable.bootstrap
#print axioms single_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
