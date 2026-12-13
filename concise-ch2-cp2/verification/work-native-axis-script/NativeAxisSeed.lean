import NativeAxisInitial

/-! Build the initial manual directly from its point expression.
The type of each intermediate proof records the predicate it realizes.
Input chains carry marks and the outer chain carries instructions. -/
set_option genInjectivity false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {P A B T : X → Prop}

def ExactPoint (Q : X → X → Prop) (e f : X) (P : X → Prop) :=
  ∃ x, P x ∧ Mark Q e f x ∧ ∀ y, P y → y=x

namespace ExactPoint
variable (h : Frame Q e f i)
include h

theorem origin : ExactPoint Q e f (Origin Q) := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  exact ⟨o,ho,Mark.zero ho,fun _ k => h.moves.zero_unique k ho⟩

theorem next (g : ExactPoint Q e f P) : ExactPoint Q e f (Next Q e f P) := by
  obtain ⟨x,hx,m,one⟩ := g
  obtain ⟨_,ho⟩ := h.reflection.origin
  obtain ⟨y,s⟩ := h.moves.sum_exists ho m.radial (.inl rfl)
  refine ⟨y,⟨x,hx,s⟩,m.step s,?_⟩
  rintro _ ⟨u,hu,step⟩
  exact h.moves.single ho (one u hu ▸ step) s

theorem join (g : ExactPoint Q e f A) (k : ExactPoint Q e f B) :
    ExactPoint Q e f (Join Q e f A B) := by
  obtain ⟨x,hx,m,first⟩ := g
  obtain ⟨y,hy,n,second⟩ := k
  obtain ⟨z,c⟩ := cell_exists h m n
  refine ⟨z,⟨x,y,hx,hy,c⟩,c.mark h,?_⟩
  rintro _ ⟨u,v,hu,hv,d⟩
  obtain rfl := first u hu
  obtain rfl := second v hv
  exact d.single h c

end ExactPoint

private def Written (Q : X → X → Prop) (e f : X) (letters P : X → Prop) :=
  ExactPoint Q e f P ∧ ∀ x, P x → Word Q e f letters x

variable (h : Frame Q e f i)
include h

private theorem empty_word (letters : X → Prop) :
    Written Q e f letters (Origin Q) :=
  ⟨ExactPoint.origin h,fun _ ho => Word.empty ho⟩

private theorem input (a : ExactPoint Q e f A) (t : Written Q e f (Mark Q e f) T) :
    Written Q e f (Mark Q e f) (Join Q e f A T) :=
  ⟨a.join h t.1,fun _ ⟨_,_,_,tail,c⟩ => Word.push (t.2 _ tail) c.1 c⟩

private theorem instruction (ins : Written Q e f (Mark Q e f) A)
    (out : ExactPoint Q e f B) (t : Written Q e f (Instruction Q e f) T) :
    Written Q e f (Instruction Q e f) (Join Q e f (Join Q e f A B) T) := by
  refine ⟨(ins.1.join h out).join h t.1,?_⟩
  rintro _ ⟨_,_,⟨_,_,premises,_,row⟩,tail,c⟩
  exact Word.push (t.2 _ tail) ⟨_,_,ins.2 _ premises,row⟩ c

theorem initial_direct :
    ∃ t, Initial Q e f t ∧ Manual Q e f t ∧ ∀ s, Initial Q e f s → s=t := by
  have z := ExactPoint.origin h
  have m1 := z.next h
  have m2 := m1.next h
  have m3 := m2.next h
  have m4 := m3.next h
  have m5 := m4.next h
  have m6 := m5.next h
  have m7 := m6.next h
  have m8 := m7.next h
  have m9 := m8.next h
  have m10 := m9.next h
  have m11 := m10.next h
  have m12 := m11.next h
  have m13 := m12.next h
  have m14 := m13.next h
  have m15 := m14.next h
  have m16 := m15.next h
  have m17 := m16.next h
  have m18 := m17.next h
  have m19 := m18.next h
  have stop := empty_word h (Mark Q e f)
  have core := fun {A : X → Prop} (tail : Written Q e f (Mark Q e f) A) =>
    input h m1 (input h m2 (input h m3 (input h m4 (input h m5 tail))))
  have root := input h m16 stop
  have six := core (input h m6 stop)
  have eight := core (input h m8 stop)
  have witness := core (input h m6 (input h m14 stop))
  have manual : Written Q e f (Instruction Q e f) (Initial Q e f) :=
    instruction h root z <| instruction h root m1 <| instruction h root m2 <|
    instruction h root m3 <| instruction h root m4 <| instruction h root m5 <|
    instruction h root m6 <| instruction h root m7 <|
    instruction h six m8 <| instruction h eight m9 <| instruction h eight m10 <|
    instruction h (core (input h m7 (input h m9 (input h m10 stop)))) m11 <|
    instruction h (input h m1 (input h m9 (input h m10 (input h m11 stop)))) m12 <|
    instruction h (input h m1 (input h m9 (input h m11 (input h m12 stop)))) m13 <|
    instruction h (input h z (core (input h m6 (input h m7 stop)))) m14 <|
    instruction h (core stop) m15 <|
    instruction h (input h m1 (input h m9 (input h m10 (input h m13 (input h m14 stop))))) m16 <|
    instruction h witness m17 <| instruction h (core stop) m18 <|
    instruction h witness m19 (empty_word h (Instruction Q e f))
  obtain ⟨t,base,_,single⟩ := manual.1
  exact ⟨t,base,manual.2 t base,single⟩

#print axioms ExactPoint.origin
#print axioms ExactPoint.next
#print axioms ExactPoint.join
#print axioms empty_word
#print axioms input
#print axioms instruction
#print axioms initial_direct
end Concise.NativeIncidenceDiagram.LocalBook.Axis
