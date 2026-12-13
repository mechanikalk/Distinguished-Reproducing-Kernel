import NativeContinuityPass

/-! The entire six-stream closure condition follows from separation at zero. Existence of an endpoint is a separate question. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

open Flow (Parameter)
variable (turn : Basis.Turning Q e f i)
include turn

theorem pass_slice (sep : Separated Q e f) (p : Relabel Q Q) (pe : p.send e=e)
    {C T D Z : X → X → Prop}
    (ha : Parameter Q e i U a) (hb : Parameter Q e i V b) (hc : Parameter Q e i C c)
    (ht : Parameter Q e i T t) (hd : Parameter Q e i D d) (hz : Parameter Q e i Z z)
    (all : ∀ j, Mark Q e j → ∃ u v w r s y, U j u ∧ V j v ∧ C j w ∧ T j r ∧ D j s ∧ Z j y ∧
        Slice Q e f u v (p.send w) r s y) :
    Slice Q e f a b (p.send c) t d z := by
  apply m.panel.slice.mpr
  refine ⟨pass_star m turn sep p pe hc ht ?_,pass_mul m turn sep hb ht hd ?_,
    pass_add m turn sep ha hd hz ?_⟩
  · intro j mj
    obtain ⟨_,_,_,_,_,_,_,_,u,v,_,_,s⟩ := all j mj
    exact ⟨_,_,u,v,(m.panel.slice.mp s).1⟩
  · intro j mj
    obtain ⟨_,_,_,_,_,_,_,u,_,v,w,_,s⟩ := all j mj
    exact ⟨_,_,_,u,v,w,(m.panel.slice.mp s).2.1⟩
  · intro j mj
    obtain ⟨_,_,_,_,_,_,u,_,_,_,v,w,s⟩ := all j mj
    exact ⟨_,_,_,u,v,w,(m.panel.slice.mp s).2.2⟩

theorem limits_of_finish (sep : Separated Q e f) (h : Finish Q e i) :
    Basis.SelectedLimits Q e f i := by
  refine ⟨h,?_⟩
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz
  exact pass_slice m turn sep p pe ha.parameter hb.parameter hc.parameter ht.parameter
    hd.parameter hz.parameter

theorem limit_iff : Basis.SelectedLimits Q e f i ↔ Finish Q e i ∧ Separated Q e f :=
  ⟨fun h => ⟨h.finish,separated_of_one m turn (limits_one_end turn h)⟩,
    fun h => limits_of_finish m turn h.2 h.1⟩

theorem unique_iff : OneEnd Q e i ↔ Separated Q e f :=
  ⟨separated_of_one m turn,unique_end m⟩

theorem table_limit_iff : Flow.TableLimits Q e f i ↔
    (∀ {U}, Flow.Printed Q e i U → Flow.FastGraph Q e U → ∃ x, End Q e U x) ∧
    Separated Q e f := by
  refine ⟨fun h => ⟨h.finish,((limit_iff m turn).mp (Basis.select_limits h)).2⟩,?_⟩
  rintro ⟨exist,sep⟩
  refine ⟨exist,?_⟩
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz
  exact pass_slice m turn sep p pe ha hb hc ht hd hz

theorem limits_unique : Basis.SelectedLimits Q e f i ↔
    ∀ U, Flow.Printed Q e i U → Flow.FastGraph Q e U → Basis.Live Q e U →
      ∃ x, End Q e U x ∧ ∀ y, End Q e U y → y=x := by
  constructor
  · intro l U pr fast live
    obtain ⟨x,h⟩ := l.finish pr fast live
    exact ⟨x,h,fun _ k => limits_one_end turn l U _ _ ⟨⟨pr,fast,k⟩,live⟩ ⟨⟨pr,fast,h⟩,live⟩⟩
  · intro u
    apply (limit_iff m turn).mpr
    refine ⟨fun {U} p g l => (u U p g l).imp fun _ h => h.1,?_⟩
    apply (unique_iff m turn).mp
    intro U x y a b
    obtain ⟨_,_,one⟩ := u U a.1.1 a.1.2.1 a.2
    exact (one x a.1.2.2).trans (one y b.1.2.2).symm

#print axioms pass_slice
#print axioms limits_of_finish
#print axioms limit_iff
#print axioms unique_iff
#print axioms table_limit_iff
#print axioms limits_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
