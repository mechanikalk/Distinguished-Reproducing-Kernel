import NativeAxisDecrease

/-! The word equation has a unique interpretation up to pointwise
equivalence, for any alphabet of points. Every solution contains the
origin. Descent through the tail excludes any extra solutions. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {A V W : X → Prop}

def WordEquation (Q : X → X → Prop) (e f : X) (A V : X → Prop) :=
  ∀ z, V z ↔ Origin Q z ∨ ∃ x y, A x ∧ V y ∧ Cell Q e f x y z

theorem word_equation : WordEquation Q e f A (Word Q e f A) := by
  intro z
  refine ⟨Word.cases,?_⟩
  rintro (ho|⟨_,_,a,w,c⟩)
  · exact Word.empty ho
  · exact w.push a c

namespace WordEquation
variable (g : WordEquation Q e f A V)
include g

theorem contains (w : Word Q e f A z) : V z :=
  w V (fun _ ho => (g _).mpr (.inl ho))
    (fun _ _ _ a tail c => (g _).mpr (.inr ⟨_,_,a,tail,c⟩))

theorem inhabited (h : Three Q e f i) : ∃ z, V z := by
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  exact ⟨_,(g _).mpr (.inl ho)⟩

theorem marked (h : Three Q e f i) (v : V z) : Mark Q e f z := by
  rcases (g z).mp v with ho|⟨_,_,_,_,cell⟩
  · exact Mark.zero ho
  · exact cell.mark h

theorem finite (h : Three Q e f i) (v : V z) : Word Q e f A z := by
  refine (g.marked h v).strong h (fun t => V t → Word Q e f A t) ?_ v
  intro t _ ih vt
  rcases (g t).mp vt with ho|⟨_,_,a,tail,c⟩
  · exact Word.empty ho
  · exact (ih _ c.2.1 (c.increases h).2 tail).push a c

end WordEquation

theorem word_equation_iff (h : Three Q e f i) :
    WordEquation Q e f A V ↔ ∀ z, V z ↔ Word Q e f A z := by
  refine ⟨fun g _ => ⟨g.finite h,g.contains⟩,?_⟩
  intro eq z
  apply (eq z).trans
  apply (word_equation z).trans
  constructor
  · rintro (ho|⟨x,y,a,w,c⟩)
    · exact .inl ho
    · exact .inr ⟨x,y,a,(eq y).mpr w,c⟩
  · rintro (ho|⟨x,y,a,v,c⟩)
    · exact .inl ho
    · exact .inr ⟨x,y,a,(eq y).mp v,c⟩

theorem word_unique (h : Three Q e f i) (v : WordEquation Q e f A V)
    (w : WordEquation Q e f A W) : ∀ z, V z ↔ W z :=
  fun z => ((word_equation_iff h).mp v z).trans ((word_equation_iff h).mp w z).symm

theorem word_fixed (h : Three Q e f i) (A : X → Prop) :
    ∃ V, WordEquation Q e f A V ∧ (∃ z, V z) ∧
      ∀ W, WordEquation Q e f A W → ∀ z, W z ↔ V z :=
  ⟨Word Q e f A,word_equation,word_equation.inhabited h,fun _ w => word_unique h w word_equation⟩

#print axioms WordEquation
#print axioms word_equation
#print axioms WordEquation.contains
#print axioms WordEquation.inhabited
#print axioms WordEquation.marked
#print axioms WordEquation.finite
#print axioms word_equation_iff
#print axioms word_unique
#print axioms word_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Axis
