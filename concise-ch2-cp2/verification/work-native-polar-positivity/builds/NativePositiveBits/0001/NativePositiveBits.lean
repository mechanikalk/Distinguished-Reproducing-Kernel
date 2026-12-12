import NativePolarLawSolution

/-! The marks and the empty row realize Boolean signals. Subtraction
from the unit realizes negation. The other two gates are the product
and the sum with a single overlap removed. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin Radial Plus Difference Both EitherBit Bit)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}

def signal (o e : X) : Bool → X
  | false => o
  | true => e

namespace Three
variable (h : Three Q e f i) (ho : Origin Q o)
include h ho

theorem signal_inj {a b : Bool} : signal o e a = signal o e b → a=b := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have ne : o≠e := fun t => p.unit_from_reflection r (t ▸ ho)
  cases a <;> cases b
  · exact fun _ => rfl
  · exact fun eq => False.elim (ne eq)
  · exact fun eq => False.elim (ne eq.symm)
  · exact fun _ => rfl

theorem bit_iff (z : X) : Bit Q e z ↔ ∃ a, z=signal o e a := by
  obtain ⟨_,p,_⟩ := h.ground
  constructor
  · rintro (hz|hz)
    · exact ⟨false,p.zero_unique hz ho⟩
    · exact ⟨true,hz⟩
  · rintro ⟨a,rfl⟩
    cases a
    · exact .inl ho
    · exact .inr rfl

theorem bit_and (a b : Bool) (z : X) :
    Both Q e f (signal o e a) (signal o e b) z ↔ z=signal o e (a && b) := by
  obtain ⟨ff,ft,tf,tt,_⟩ := h.drawing_arithmetic.truth o ho z
  cases a <;> cases b
  · exact ff
  · exact ft
  · exact tf
  · exact tt

theorem bit_or (a b : Bool) (z : X) :
    EitherBit Q e f (signal o e a) (signal o e b) z ↔ z=signal o e (a || b) := by
  obtain ⟨_,_,_,_,ff,ft,tf,tt⟩ := h.drawing_arithmetic.truth o ho z
  cases a <;> cases b
  · exact ff
  · exact ft
  · exact tf
  · exact tt

theorem bit_not (a : Bool) (z : X) :
    Difference Q e f e (signal o e a) z ↔ z=signal o e (!a) := by
  obtain ⟨_,p,_⟩ := h.ground
  have sum := p.plus_zero (.inl rfl) ho
  have test : Plus Q e f (signal o e a) (signal o e (!a)) e := by
    cases a
    · exact p.commute ho sum
    · exact sum
  exact ⟨fun diff => p.cancel ho diff test,fun eq => eq.symm ▸ test⟩

#print axioms signal
#print axioms signal_inj
#print axioms bit_iff
#print axioms bit_and
#print axioms bit_or
#print axioms bit_not
end Three
end Concise.NativeIncidenceDiagram.LocalBook
