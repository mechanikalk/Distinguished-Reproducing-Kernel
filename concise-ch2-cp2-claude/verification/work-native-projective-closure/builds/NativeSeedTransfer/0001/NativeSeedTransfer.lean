import NativeSeedSlice

/-! A family of observations may be indexed by any type. When the
three radial comparisons pass to the reported values, the arithmetic
graphs also pass to them. Constants for the origin and unit suffice. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


variable {I : Type} {L : (I → X) → X → Prop} {U V W : I → X}

def Along (L : (I → X) → X → Prop) (T : X → X → X → Prop) :=
  ∀ {U V W x y z}, L U x → L V y → L W z → (∀ n, T (U n) (V n) (W n)) → T x y z

def KeepSlices (Q : X → X → Prop) (e f : X) (L : (I → X) → X → Prop) :=
  ∀ (p : Relabel Q Q), p.send e=e →
    ∀ {A B C T D Z a b c t d z}, L A a → L B b → L C c → L T t → L D d → L Z z →
      (∀ n, Slice Q e f (A n) (B n) (p.send (C n)) (T n) (D n) (Z n)) →
      Slice Q e f a b (p.send c) t d z

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i) (closed : KeepSlices Q e f L)
include h closed

theorem keep_plus (unit : L (fun _ => e) e) : Along L (Plus Q e f) := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  intro U V W x y z u v w add
  have step (n : I) : Slice Q e f (U n) (V n) e e (V n) (W n) :=
    h.slice.mpr ⟨p.conj_unit r,p.times_one r ((p.vertical ho).mpr (add n)).axes.2.1,add n⟩
  exact (h.slice.mp (closed (identityRelabel Q) rfl u v unit unit v w step)).2.2

theorem keep_times (ho : Origin Q o) (zero : L (fun _ => o) o) : Along L (Times Q e f) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨g,ge,_,eq⟩ := p.conj_map r
  intro U V W x y z u v w mul
  have step (n : I) : Slice Q e f o (U n) (g.send (V n)) (V n) (W n) (W n) := by
    have axis : Radial Q e (V n) := by obtain ⟨_,_,_,a,_⟩ := mul n; exact a.2.1
    obtain ⟨_,star⟩ := p.conjugate_exists r axis
    exact h.slice.mpr ⟨(eq star).symm ▸ p.conj_involutive r pr h.no_box star,mul n,
      p.commute ho (p.plus_zero (product_axis (mul n)) ho)⟩
  exact (h.slice.mp (closed g ge zero u v v w w step)).2.1

theorem keep_star (ho : Origin Q o) (zero : L (fun _ => o) o) (unit : L (fun _ => e) e)
    (u : L U x) (v : L V y) (c : ∀ n, Conjugate Q e f (U n) (V n)) :
    Conjugate Q e f x y := by
  obtain ⟨_,p,_,_⟩ := h.toPanel
  have step (n : I) : Slice Q e f o e (U n) (V n) (V n) (V n) :=
    h.slice.mpr ⟨c n,p.one_times (c n).2.1,p.commute ho (p.plus_zero (c n).2.1 ho)⟩
  exact (h.slice.mp (closed (identityRelabel Q) rfl zero unit u v v v step)).1

#print axioms keep_plus
#print axioms keep_times
#print axioms keep_star
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
