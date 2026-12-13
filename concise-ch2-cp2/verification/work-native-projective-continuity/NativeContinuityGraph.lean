import NativeContinuityRows

/-! The full printed and the live cases have the same continuity argument. The full case also asks for endpoints of graphs without a given point emitter. -/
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

variable (turn : Basis.Turning Q e f i)
include turn

theorem graph_iff : Flow.GraphClosed Q e i ↔ Flow.TableLimits Q e f i := by
  refine ⟨fun g => (table_limit_iff m turn).mpr ⟨g.finish,?_⟩,Flow.TableLimits.graph m.panel⟩
  apply separated_of_still m
  intro o ho x hx
  have zero : Flow.At Q e i (Basis.Still Q e o) o :=
    ⟨turn.still_printed ho,turn.still_fast ho,fun _ _ =>
      ⟨o,.zero ho,fun _ _ _ _ u => .inl u.2⟩⟩
  have also : Flow.At Q e i (Basis.Still Q e o) x := ⟨zero.1,zero.2.1,hx⟩
  have oo := m.panel.moves.plus_zero (zero_axis ho) ho
  have out := g.plus zero zero also
    (fun _ mj => ⟨o,o,o,⟨mj,rfl⟩,⟨mj,rfl⟩,⟨mj,rfl⟩,(m.panel.plus_iff _ _ _).mpr oo⟩)
  exact m.panel.moves.single ho ((m.panel.plus_iff _ _ _).mp out) oo

theorem pass_inverse (sep : Separated Q e f)
    (hx : Flow.Parameter Q e i U x) (hy : Flow.Parameter Q e i V y)
    (all : ∀ j, Mark Q e j → ∃ u v, U j u ∧ V j v ∧ Projective.inverse Q e u v) :
    (¬ Origin Q x ∧ ¬ Origin Q y) ∧ Projective.inverse Q e x y ∧ Projective.inverse Q e y x := by
  have one : Flow.Parameter Q e i (fun _ a => a=e) e :=
    .inr ⟨.inr rfl,fun _ _ _ => Iff.rfl⟩
  have inv := pass_mul m turn sep hx hy one (by
    intro j mj
    obtain ⟨_,_,u,v,mul⟩ := all j mj
    exact ⟨_,_,e,u,v,rfl,(m.panel.inverse_iff _ _).mp mul⟩)
  exact ⟨m.panel.moves.factors_nonzero m.panel.reflection m.panel.projection inv m.tests.unit,
    (m.panel.inverse_iff _ _).mpr inv,(m.panel.inverse_iff _ _).mpr (m.panel.drawing_comm inv)⟩

#print axioms graph_iff
#print axioms pass_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
