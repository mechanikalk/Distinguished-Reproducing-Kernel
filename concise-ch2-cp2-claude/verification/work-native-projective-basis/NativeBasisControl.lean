import NativeBasisStreams

/-! The slice test restricted to streams with an explicit point output
at each step. The full test implies this restriction, and the converse
only needs realizations for fast printed graphs. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {e f i x : X} {U : X → X → Prop}

def Control (Q : X → X → Prop) (e i : X) (U : X → X → Prop) (x : X) :=
  Run Q e i U x ∨ ((Origin Q x ∨ x=e) ∧ ∀ j, Mark Q e j → ∀ y, U j y ↔ y=x)

structure SelectedLimits (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {U}, Flow.Printed Q e i U → Flow.FastGraph Q e U → Live Q e U → ∃ x, Flow.End Q e U x
  closed : ∀ (p : Relabel Q Q), p.send e=e →
    ∀ {A B C T D Z a b c t d z},
      Control Q e i A a → Control Q e i B b → Control Q e i C c →
      Control Q e i T t → Control Q e i D d → Control Q e i Z z →
      (∀ j, Mark Q e j → ∃ u v w r s y, A j u ∧ B j v ∧ C j w ∧ T j r ∧ D j s ∧ Z j y ∧
        Slice Q e f u v (p.send w) r s y) →
      Slice Q e f a b (p.send c) t d z

theorem Control.parameter (c : Control Q e i U x) : Flow.Parameter Q e i U x :=
  c.imp_left And.left

theorem select_limits (l : Flow.TableLimits Q e f i) : SelectedLimits Q e f i := by
  refine ⟨fun pr fast _ => l.finish pr fast,?_⟩
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz
  exact l.closed p pe ha.parameter hb.parameter hc.parameter ht.parameter hd.parameter hz.parameter

theorem SelectedLimits.all_limits (l : SelectedLimits Q e f i)
    (live : ∀ {U}, Flow.Printed Q e i U → Flow.FastGraph Q e U → Live Q e U) :
    Flow.TableLimits Q e f i := by
  have lift {U x} (p : Flow.Parameter Q e i U x) : Control Q e i U x :=
    p.imp_left fun g => ⟨g,live g.1 g.2.1⟩
  refine ⟨fun pr fast => l.finish pr fast (live pr fast),?_⟩
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz
  exact l.closed p pe (lift ha) (lift hb) (lift hc) (lift ht) (lift hd) (lift hz)

#print axioms Control
#print axioms SelectedLimits
#print axioms Control.parameter
#print axioms select_limits
#print axioms SelectedLimits.all_limits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
