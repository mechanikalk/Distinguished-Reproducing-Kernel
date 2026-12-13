import NativeAxisSolution

/-! A location can be witnessed before one knows anything about equality
signals. Both the cell and the path on which to count skips are available
in the very same packed prefix. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral Origin)
variable {X : Type} {Q : X → X → Prop} {e f i a b x y k : X} {n j : Nat}

/-- Reuse the first steps of a drawing. No totality assumption on addition. -/
theorem earlier_key (key : Numeral Q e f n x) (le : j ≤ n) :
    ∃ y, Numeral Q e f j y := by
  induction le generalizing x with
  | refl => exact ⟨x,key⟩
  | step _ ih =>
    obtain ⟨_,g,_⟩ := key
    exact ih g

/-- In a packed descending prefix every earlier address has a position.
The position is a number of skips. Every drawing of that position works. -/
theorem position (packed : Pack Q e f (Before n) a) (lt : j < n) :
    ∃ d, d < n ∧ ∃ x, Numeral Q e f j x ∧
      ∀ k, Numeral Q e f d k → Locate Q e f a k x := by
  induction n generalizing a with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m ih =>
    cases packed with
    | push head tail c =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|less
      · subst j
        exact ⟨0,Nat.zero_lt_succ m,_,head,fun _ ho _ first _ => first _ _ _ c ho⟩
      · obtain ⟨d,bound,x,key,loc⟩ := ih tail less
        refine ⟨d.succ,Nat.succ_lt_succ bound,x,key,?_⟩
        rintro _ ⟨u,hu,step⟩ P first next
        exact next _ _ _ _ _ c step (loc u hu P first next)

theorem visible (packed : Pack Q e f (Before n) a) (lt : j < n) :
    ∃ x k, Numeral Q e f j x ∧ Locate Q e f a k x := by
  obtain ⟨d,bound,x,key,loc⟩ := position packed lt
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m =>
    cases packed with
    | push head _ _ =>
      obtain ⟨k,hk⟩ := earlier_key head (Nat.le_of_lt_succ bound)
      exact ⟨x,k,key,loc k hk⟩

/-- Require truth at every occupied position, before identifying equal symbols. -/
def ByLocation (Q : X → X → Prop) (e f : X) (V : X → Prop) (a : X) :=
  ∀ k x, Locate Q e f a k x → V x

theorem byLocation_iff (g : Frame Q e f i) (V : X → Prop) (a : X) :
    ByLocation Q e f V a ↔ Holds Q e f V a := by
  constructor
  · intro h x hit
    obtain ⟨k,_,loc⟩ := hit_locate g hit
    exact h k x loc
  · exact fun h _ x loc => h x (locate_hit g loc)

#print axioms earlier_key
#print axioms position
#print axioms visible
#print axioms ByLocation
#print axioms byLocation_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
