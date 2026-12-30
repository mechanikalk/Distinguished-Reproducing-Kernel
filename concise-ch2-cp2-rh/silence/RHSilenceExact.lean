import RHSilenceRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Restrict the comparison equality to second inputs that have a
    representative. A reading includes just such a representative. -/
theorem silence_forward (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) (k a b : X) (ke : Q k e)
    (h : CrossReading Q e f k e a b) : CrossReading Q e f d e a b := by
  apply (same k a b ke ?_).mp h
  obtain ⟨_,_,_,t,_,ft,ta,_⟩ := h
  exact ⟨t,ft,ta⟩

/-- The reverse implication at k=e and a blank second input pins
    every output to the first unit. -/
theorem silence_return (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (h : CrossReading Q e f d e o v) : Contact.Row Q e v := by
  have fo : Contact.A Q f o := .inr (fun g => Exists.elim g (fun i w => zero i w.2))
  obtain ⟨en,_,ev,_,x,_,_,xe,_,xv⟩ :=
    (same e o v ee ⟨o,fo,fun _ _ => Iff.rfl⟩).mpr h
  exact echo_separate sym norm ee en ev (fun i ei => (xe i ei).symm.trans (xv i ei))

/-- Scale a live input to the unit. The blank remains blank. -/
theorem silence_scale (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (us : Q u s) (h : CrossReading Q e f d u o v) : Contact.Row Q u v := by
  obtain ⟨_,_,pair,eu⟩ := echo_move sym norm ee h.1 us
  obtain ⟨w,wo⟩ := pair.1.2.1 o
  obtain ⟨i,iv⟩ := pair.1.2.1 v
  have row := silence_return sym norm ee ((sc_origin pair wo).mpr zero) same
    (corner_pair sym (rb_shift_back pair) eu wo iv h)
  exact rw_pair_congr pair eu iv row

/-- Set the last summand to zero. Association gives u + 0 = v
    and v + 0 = u. If both are blank their rows agree already. -/
theorem silence_determined (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v := by
  have blank (k : X) : Contact.A Q k o := .inr (fun z => Exists.elim z (fun t n => zero t n.2))
  have ea := h.2.1
  have ao : CrossReading Q e f d a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym norm ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  rcases echo_cases sym norm ee u with zu|⟨s,us⟩
  · rcases echo_cases sym norm ee v with zv|⟨t,vt⟩
    · exact fun t => ⟨fun hit => (zu t hit).elim,fun hit => (zv t hit).elim⟩
    exact am_rev (silence_scale sym norm ee zero same vt (assoc a o a v u ao g h))
  exact silence_scale sym norm ee zero same us (assoc a o a u v ao h g)

#print axioms silence_forward
#print axioms silence_return
#print axioms silence_scale
#print axioms silence_determined
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
