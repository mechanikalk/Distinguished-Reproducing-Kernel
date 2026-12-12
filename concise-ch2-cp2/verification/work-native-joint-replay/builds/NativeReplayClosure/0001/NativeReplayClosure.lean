import NativeReplayValidity
import NativeReplayPureBoundary
import NativeReplayOmissions

/-! Link the checked implications to the solution of the simultaneous
equation. The chart is among the conclusions of both forward searches.
Deleting any address gives a distinct task in the same archive. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open NativeClaimRecovery (Recoverable)
variable {X I : Type} {Q : X → X → Prop} {e f i : X}

def Live (Q : X → X → Prop) (e f i : X) :=
  Equation (meaning Q e f i) ∧ ∃ n, meaning Q e f i n

theorem basis_drawing :
    Holds (meaning Q e f i) (basis .drawing) ↔ Ground Q e f i := by
  constructor
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩
  · intro h n hn
    simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact h.noBox
    · exact h.grid
    · exact h.finite
    · exact h.rapid
    · exact h.hits

theorem basis_iff (s : Route) : Holds (meaning Q e f i) (basis s) ↔ Live Q e f i := by
  constructor
  · intro h
    refine Pure.nonempty_iff.mpr (fun n => ⟨outside Q e f i n,fun hn => ?_⟩)
    exact (consequence s n).mp hn _ (sound_rules Q e f i) h
  · intro h n hn
    have small (r : Route) : (basis r).all (fun j => decide (j<35))=true := by cases r <;> decide
    exact (Pure.nonempty_iff.mp h n).mpr (of_decide_eq_true (List.all_eq_true.mp (small s) n hn))

theorem live_iff : Live Q e f i ↔ Ground Q e f i :=
  (basis_iff .drawing).symm.trans basis_drawing

theorem recoverable_iff :
    Recoverable rules (meaning Q e f i) ∧ (∃ n, meaning Q e f i n) ↔ Ground Q e f i := by
  rw [← equation_recovery]
  exact live_iff

theorem equation_on_plane (h : ¬ Box Q) :
    Equation (meaning Q e f i) ↔ MarkedChart Q e f i :=
  ⟨fun he => (live_iff.mp ⟨he,0,h⟩).chart,fun hc =>
    (live_iff.mpr ((ground_iff _ _ _ _).mpr hc)).1⟩

theorem unique_interpretation (h : Live Q e f i) (V : Interpretation)
    (hv : Equation V) (hx : ∃ n, V n) : ∀ n, V n ↔ meaning Q e f i n :=
  Pure.unique_nonempty hv hx h.1 h.2

/-- Every actual query is read back. The result makes sense even for
numbers from a different producer if they pass the checker. -/
def Realized (Q : X → X → Prop) (u : PointState X (Bank I)) (i : X) :=
  Filed Q u ∧ Live Q u.e u.f i ∧
  (∀ s, Holds (meaning Q u.e u.f i) (basis s)) ∧
  ∀ a : Fin 35, a.val ∉ omitOne a ∧ Holds (meaning Q u.e u.f i) (omitOne a) ∧
    meaning Q u.e u.f i a.val

theorem Filed.realized {u : PointState X (Bank I)} (h : Filed Q u)
    (r : Route) (hs : Holds (meaning Q u.e u.f i) (basis r)) : Realized Q u i := by
  have hv := sound_rules Q u.e u.f i
  have hall := h.replay (.inl r) hv hs
  have live : Live Q u.e u.f i := Pure.nonempty_iff.mpr
    (fun n => ⟨outside _ _ _ _ n,hall n⟩)
  refine ⟨h,live,fun s => (basis_iff s).mpr live,fun a => ?_⟩
  have hd := h.recover a hv (fun n hn _ => hall n hn)
  exact ⟨hd.1,fun n hm => hall n ((omit_iff a n).mp hm).1,hd.2⟩

theorem Realized.proves {u : PointState X (Bank I)} (h : Realized Q u i)
    (s : Route) (n : Nat) (hn : n<35) : meaning Q u.e u.f i n :=
  h.1.replay (.inl s) (sound_rules _ _ _ _) (h.2.2.1 s) _ hn

theorem Realized.foundations {u : PointState X (Bank I)} (h : Realized Q u i) :
    Foundations Q u.e u.f :=
  h.proves .point 25 (by decide)

#print axioms basis_iff
#print axioms live_iff
#print axioms recoverable_iff
#print axioms equation_on_plane
#print axioms Filed.realized
#print axioms Realized.foundations
end Concise.NativeIncidenceDiagram.Journal
