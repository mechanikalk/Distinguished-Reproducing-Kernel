import NativeAxisRootBridge

/-! Compare input and output drawings by removing matching unit steps.
Every comparison in the initial diagram reaches the origin on one
side with at least one step remaining on the other side. -/
set_option genInjectivity false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i t : X}
variable {A B T D : X → Prop}

private def Apart (A B : X → Prop) := ∀ x, A x → B x → False

private def Omits (Q : X → X → Prop) (e f : X) (A B : X → Prop) :=
  ∀ a b, A a → B b → ¬ Hit Q e f b a

private def Proper (Q : X → X → Prop) (e f : X) (T : X → Prop) :=
  ∀ t, T t → ∀ a b, Entry Q e f t a b → ¬ Hit Q e f b a

variable (h : Frame Q e f i)
include h

private theorem zero_left (point : ExactPoint Q e f B) : Apart (Origin Q) (Next Q e f B) := by
  rintro x ho ⟨y,hy,s⟩
  obtain ⟨_,_,m,single⟩ := point
  exact h.fresh y x ((single y hy).symm ▸ m) s ho

private theorem zero_right (point : ExactPoint Q e f A) : Apart (Next Q e f A) (Origin Q) :=
  fun x hx ho => zero_left h point x ho hx

private theorem cancel (prev : Apart A B) : Apart (Next Q e f A) (Next Q e f B) := by
  rintro _ ⟨a,ha,s⟩ ⟨b,hb,t⟩
  obtain ⟨_,ho⟩ := h.reflection.origin
  obtain rfl := h.moves.cancel ho (h.moves.commute ho s) (h.moves.commute ho t)
  exact prev a ha hb

private theorem empty : Omits Q e f (Origin Q) B :=
  fun _ _ ho _ => hit_empty h ho

private theorem push (head : Apart A B) (tail : Omits Q e f D B) :
    Omits Q e f (Join Q e f A D) B := by
  rintro _ b ⟨x,d,hx,hd,c⟩ hb hit
  rcases (hit_cell h c).mp hit with rfl|old
  · exact head _ hx hb
  · exact tail d b hd hb old

private theorem last : Proper Q e f (Origin Q) :=
  fun _ ho _ _ ⟨_,hit,_⟩ => False.elim (hit_empty h ho hit)

private theorem prepend (row : Omits Q e f A B) (tail : Proper Q e f T) :
    Proper Q e f (Join Q e f (Join Q e f A B) T) := by
  rintro _ ⟨r,w,⟨u,v,hu,hv,c⟩,hw,p⟩ a b ⟨z,seen,k⟩
  rcases (hit_cell h p).mp seen with rfl|old
  · obtain ⟨rfl,rfl⟩ := cell_injective h c k
    exact row u v hu hv
  · exact tail w hw a b ⟨z,old,k⟩

theorem proper_direct (base : Initial Q e f t) :
    ∀ a b, Entry Q e f t a b → ¬ Hit Q e f b a := by
  suffices Proper Q e f (Initial Q e f) from this t base
  repeat' first
    | apply prepend h
    | exact last h
    | apply push h
    | exact empty h
    | apply cancel h
    | apply zero_left h
    | apply zero_right h
    | apply ExactPoint.next h
    | exact ExactPoint.origin h

#print axioms zero_left
#print axioms cancel
#print axioms proper_direct
end Concise.NativeIncidenceDiagram.LocalBook.Axis
