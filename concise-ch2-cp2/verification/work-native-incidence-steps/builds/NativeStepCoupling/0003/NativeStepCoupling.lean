import NativeStepLedger

/-! Logical interface of two exact-support equations. The family C is
arbitrary. It need not have a member. The connection at 29 specifies
a universal statement about candidates, while 17 is a property shared
by their realizations. No test assumes a successful candidate. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
variable {U V : Interpretation} {C : Nat → Type}

structure Linked (C : Nat → Type) (U V : Interpretation) : Prop where
  live : V 16 ↔ Journal.Equation U ∧ ∃ n, U n
  dimension : U 29 ↔ ∀ m, C m → m=2
  reverse : ∀ m, C m → V 17

def Full (U V : Interpretation) := (∀ n, U n ↔ n<35) ∧ (∀ n, V n ↔ n<18)

/-- Under the second equation, any candidate makes the first
interpretation live. At the candidate's dimension the universal
claim of the first book is therefore true. This proves the universal
claim even if no candidate exists. -/
theorem Linked.forces_dimension (h : Linked C U V) (hv : Equation V) : U 29 := by
  apply h.dimension.mpr
  intro m c
  have full := nonempty_iff.mp ⟨hv,17,h.reverse m c⟩
  have u := h.live.mp ((full 16).mpr (by decide))
  exact h.dimension.mp ((Journal.Pure.nonempty_iff.mp u 29).mpr (by decide)) m c

theorem Linked.exact (h : Linked C U V) :
    Journal.Equation U ∧ Equation V ↔ Full U V := by
  constructor
  · rintro ⟨hu,hv⟩
    have live : Journal.Equation U ∧ ∃ n, U n := ⟨hu,29,h.forces_dimension hv⟩
    exact ⟨Journal.Pure.nonempty_iff.mp live,nonempty_iff.mp ⟨hv,16,h.live.mpr live⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨(Journal.Pure.nonempty_iff.mpr a).1,(nonempty_iff.mpr b).1⟩

theorem Linked.unique {D : Nat → Type} {W Z : Interpretation}
    (h : Linked C U V) (g : Linked D W Z)
    (a : Journal.Equation U ∧ Equation V) (b : Journal.Equation W ∧ Equation Z) :
    (∀ n, U n ↔ W n) ∧ (∀ n, V n ↔ Z n) :=
  ⟨fun n => ((h.exact.mp a).1 n).trans ((g.exact.mp b).1 n).symm,
   fun n => ((h.exact.mp a).2 n).trans ((g.exact.mp b).2 n).symm⟩

/-- The equations and the live connection alone still allow the
empty pair. Both additional semantic links matter in the abstract. -/
def dark : Interpretation := fun _ => False

theorem empty_control :
    Journal.Equation dark ∧ Equation dark ∧
    (dark 16 ↔ Journal.Equation dark ∧ ∃ n, dark n) ∧
    (dark 29 ↔ ∀ m, Unit → m=2) ∧ (∀ _m : Nat, Empty → dark 17) ∧ ¬ Full dark dark := by
  have hu : Journal.Equation dark := Journal.Pure.equation_iff.mpr
    (fun _ => ⟨False.elim,And.left⟩)
  have hv : Equation dark := equation_iff.mpr (fun _ => ⟨False.elim,And.left⟩)
  exact ⟨hu,hv,⟨False.elim,fun h => h.2.elim (fun _ hn => hn)⟩,
    ⟨False.elim,fun h => Nat.noConfusion (h 0 ())⟩,fun _ a => Empty.elim a,
    fun hf => (hf.1 0).mpr (by decide)⟩

#print axioms Linked.forces_dimension
#print axioms Linked.exact
#print axioms Linked.unique
#print axioms empty_control
end Concise.NativeIncidenceDiagram.TransferBook
