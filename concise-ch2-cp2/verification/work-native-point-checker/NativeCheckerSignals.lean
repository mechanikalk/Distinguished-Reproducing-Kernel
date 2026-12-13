import NativeCheckerLanguage

/-! Compare numeral points by cancelling their unit steps. The two
list searches combine their individual readings through the point
gates, including the empty disjunction and empty conjunction. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Numeral)
variable {X : Type} {Q : X → X → Prop} {e f i o x y : X}
variable (h : Three Q e f i)
include h

theorem numeral_iff {m n : Nat} {x y : X}
    (hx : Numeral Q e f m x) (hy : Numeral Q e f n y) : x=y ↔ m=n := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun j => ∀ {u v : X} {k : Nat}, Numeral Q e f j u →
    Numeral Q e f k v → (u=v ↔ j=k)) ?_ ?_ m hx hy
  · intro u v k hu
    refine Nat.casesOn (motive := fun t => Numeral Q e f t v → (u=v ↔ 0=t)) k ?_ ?_
    · exact fun hv => ⟨fun _ => rfl,fun _ => p.zero_unique hu hv⟩
    · intro n hv
      exact ⟨fun eq => False.elim (h.mark_nonzero ⟨n,hv⟩ (eq ▸ (show Origin Q u from hu))),
        fun eq => Nat.noConfusion eq⟩
  · intro j ih u v k hu
    refine Nat.casesOn (motive := fun t => Numeral Q e f t v → (u=v ↔ j.succ=t)) k ?_ ?_
    · intro hv
      exact ⟨fun eq => False.elim (h.mark_nonzero ⟨j,hu⟩ (eq.symm ▸ (show Origin Q v from hv))),
        fun eq => Nat.noConfusion eq⟩
    · intro n hv
      obtain ⟨a,ha,sa⟩ := hu
      obtain ⟨b,hb,sb⟩ := hv
      constructor
      · intro eq
        subst v
        exact congrArg Nat.succ ((ih ha hb).mp (p.cancel ho (p.commute ho sa) (p.commute ho sb)))
      · intro eq
        obtain rfl := (ih ha hb).mpr (Nat.succ.inj eq)
        exact p.single ho sa sb

private theorem same_signal (ho : Origin Q o) {m n : Nat}
    (hx : Numeral Q e f m x) (hy : Numeral Q e f n y) (z : X) :
    Same Q e x y z ↔ z=signal o e (decide (m=n)) := by
  obtain ⟨_,p,_⟩ := h.ground
  have t := numeral_iff h hx hy
  by_cases eq : m=n
  · rw [decide_eq_true eq]
    exact ⟨fun g => (g.resolve_right (fun k => k.1 (t.mpr eq))).2,
      fun hz => .inl ⟨t.mpr eq,hz⟩⟩
  · rw [decide_eq_false eq]
    exact ⟨fun g => p.zero_unique (g.resolve_left (fun k => eq (t.mp k.1))).2 ho,
      fun hz => .inr ⟨fun a => eq (t.mp a),(show z=o from hz).symm ▸ ho⟩⟩

private theorem contains_signal (ho : Origin Q o) {m : Nat} {xs : List Nat} {us : List X}
    (hx : Numeral Q e f m x) (a : Coded Q e f xs us) (z : X) :
    Contains Q e f x us z ↔ z=signal o e (LocalCheck.present m xs) := by
  induction a generalizing z with
  | nil =>
    obtain ⟨_,p,_⟩ := h.ground
    exact ⟨fun hz => p.zero_unique hz ho,fun hz => (show z=o from hz).symm ▸ ho⟩
  | @cons n y ns ys hy _ ih =>
    have sa := same_signal h ho hx hy
    have gate := h.bit_or ho (decide (m=n)) (LocalCheck.present m ns) z
    constructor
    · rintro ⟨u,v,hu,hv,g⟩
      obtain rfl := (sa u).mp hu
      obtain rfl := (ih v).mp hv
      exact gate.mp g
    · intro hz
      exact ⟨_,_,(sa _).mpr rfl,(ih _).mpr rfl,gate.mpr hz⟩

private theorem covers_signal (ho : Origin Q o) {xs ys : List Nat} {us vs : List X}
    (a : Coded Q e f xs us) (b : Coded Q e f ys vs) (z : X) :
    Covers Q e f us vs z ↔ z=signal o e (LocalCheck.includes xs ys) := by
  induction b generalizing z with
  | nil => exact Iff.rfl
  | @cons n y ns vs hy _ ih =>
    have sa := contains_signal h ho hy a
    have gate := h.bit_and ho (LocalCheck.present n xs) (LocalCheck.includes xs ns) z
    constructor
    · rintro ⟨u,v,hu,hv,g⟩
      obtain rfl := (sa u).mp hu
      obtain rfl := (ih v).mp hv
      exact gate.mp g
    · intro hz
      exact ⟨_,_,(sa _).mpr rfl,(ih _).mpr rfl,gate.mpr hz⟩

theorem covers_iff {xs ys : List Nat} {us vs : List X}
    (a : Coded Q e f xs us) (b : Coded Q e f ys vs) :
    Covers Q e f us vs e ↔ LocalCheck.includes xs ys=true := by
  obtain ⟨_,_,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  apply (covers_signal h ho a b e).trans
  exact ⟨fun g => h.signal_inj ho (b:=true) g.symm,fun g => congrArg (signal o e) g.symm⟩

#print axioms numeral_iff
#print axioms same_signal
#print axioms contains_signal
#print axioms covers_signal
#print axioms covers_iff
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
