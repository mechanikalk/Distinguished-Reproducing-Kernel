import NativeAxisMarks

/-! The comparison with Lean natural indices is separate from the
unnumbered equations for marks, recursion and the checker. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

variable (h : Frame Q e f i)
include h

theorem number (n : Nat) : ∃ x, Numeral Q e f n x := by
  obtain ⟨_,p,r,_,_⟩ := id h
  obtain ⟨o,ho⟩ := r.origin
  refine Nat.rec (motive := fun m => ∃ x, Numeral Q e f m x) ⟨o,ho⟩ ?_ n
  intro _ prev
  obtain ⟨z,hz⟩ := prev
  obtain ⟨y,g⟩ := p.sum_exists ho (Mark.of_numeral hz).radial (.inl rfl)
  exact ⟨y,z,hz,g⟩

theorem numeral_iff (a : Numeral Q e f m x) (b : Numeral Q e f n y) : x=y ↔ m=n := by
  obtain ⟨_,p,r,_,_⟩ := id h
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun j => ∀ {u v : X} {k : Nat}, Numeral Q e f j u →
    Numeral Q e f k v → (u=v ↔ j=k)) ?_ ?_ m a b
  · intro u v k hu
    refine Nat.casesOn (motive := fun t => Numeral Q e f t v → (u=v ↔ 0=t)) k ?_ ?_
    · exact fun hv => ⟨fun _ => rfl,fun _ => p.zero_unique hu hv⟩
    · rintro _ ⟨_,g,s⟩
      exact ⟨fun eq => False.elim (h.fresh _ _ (Mark.of_numeral g) s
        (eq ▸ (show Origin Q u from hu))),fun eq => Nat.noConfusion eq⟩
  · intro j ih u v k hu
    obtain ⟨_,prev,inc⟩ := hu
    refine Nat.casesOn (motive := fun t => Numeral Q e f t v → (u=v ↔ j.succ=t)) k ?_ ?_
    · intro hv
      exact ⟨fun eq => False.elim (h.fresh _ _ (Mark.of_numeral prev) inc
        (eq.symm ▸ (show Origin Q v from hv))),fun eq => Nat.noConfusion eq⟩
    · rintro _ ⟨_,earlier,k⟩
      constructor
      · intro eq; subst v
        exact congrArg Nat.succ ((ih prev earlier).mp (p.cancel ho (p.commute ho inc) (p.commute ho k)))
      · intro eq
        obtain rfl := (ih prev earlier).mpr (Nat.succ.inj eq)
        exact p.single ho inc k

#print axioms numeral_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
