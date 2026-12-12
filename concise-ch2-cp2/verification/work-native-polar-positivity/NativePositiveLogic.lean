import NativePositiveSyntax

/-! Finite refutation trees over signed NAND formulas. Atomic demands
move to the two wire lists. A leaf closes on an explicit common wire.
Each decision produces either a tree or an assignment meeting every
demand. No list of all valuations is assumed. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook

inductive Demand where
  | on : Formula → Demand
  | off : Formula → Demand

inductive Conflict : List Nat → List Nat → List Demand → Prop where
  | wire {t f : List Nat} {n : Nat} :
      n ∈ t → n ∈ f → Conflict t f []
  | on_atom {t f : List Nat} {n : Nat} {s : List Demand} :
      Conflict (n::t) f s → Conflict t f (.on (.atom n)::s)
  | off_atom {t f : List Nat} {n : Nat} {s : List Demand} :
      Conflict t (n::f) s → Conflict t f (.off (.atom n)::s)
  | on_nand {t f : List Nat} {p q : Formula} {s : List Demand} :
      Conflict t f (.off p::s) → Conflict t f (.off q::s) →
      Conflict t f (.on (.nand p q)::s)
  | off_nand {t f : List Nat} {p q : Formula} {s : List Demand} :
      Conflict t f (.on p::.on q::s) → Conflict t f (.off (.nand p q)::s)

def Provable (p : Formula) := Conflict [] [] [.off p]

namespace Conflict

def Matches (v : Nat → Bool) (t f : List Nat) :=
  (∀ n, n ∈ t → v n=true) ∧ (∀ n, n ∈ f → v n=false)

def Meets (v : Nat → Bool) : List Demand → Prop
  | [] => True
  | .on p::s => p.eval v=true ∧ Meets v s
  | .off p::s => p.eval v=false ∧ Meets v s

variable {t f : List Nat} {n : Nat} {s : List Demand}

private theorem push {v : Nat → Bool} {x : Bool} (h : v n=x)
    (old : ∀ j, j ∈ t → v j=x) : ∀ j, j ∈ n::t → v j=x := by
  intro j hj
  cases hj with
  | head => exact h
  | tail _ g => exact old _ g

theorem sound (k : Conflict t f s) (v : Nat → Bool) :
    Matches v t f → Meets v s → False := by
  induction k with
  | wire a b =>
    intro h _
    exact Bool.noConfusion ((h.1 _ a).symm.trans (h.2 _ b))
  | on_atom _ ih =>
    intro h hv
    exact ih ⟨push hv.1 h.1,h.2⟩ hv.2
  | off_atom _ ih =>
    intro h hv
    exact ih ⟨h.1,push hv.1 h.2⟩ hv.2
  | @on_nand _ _ p q _ _ _ ih jh =>
    intro h hv
    have yes : (!(p.eval v && q.eval v))=true := hv.1
    cases hp : p.eval v with
    | false => exact ih h ⟨hp,hv.2⟩
    | true =>
      cases hq : q.eval v with
      | false => exact jh h ⟨hq,hv.2⟩
      | true => rw [hp,hq] at yes; exact Bool.noConfusion yes
  | @off_nand _ _ p q _ _ ih =>
    intro h hv
    have no : (!(p.eval v && q.eval v))=false := hv.1
    cases hp : p.eval v with
    | false => rw [hp] at no; exact Bool.noConfusion no
    | true =>
      cases hq : q.eval v with
      | false => rw [hp,hq] at no; exact Bool.noConfusion no
      | true => exact ih h ⟨hp,hq,hv.2⟩

/-- Only the wires explicitly listed as true are switched on. -/
def assign : List Nat → Nat → Bool
  | [], _ => false
  | k::xs, j => if j=k then true else assign xs j

theorem assigned (l : List Nat) (k : Nat) : assign l k=true ↔ k ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; cases h
  | cons m xs ih =>
    change (if k=m then true else assign xs k)=true ↔ k ∈ m::xs
    by_cases eq : k=m
    · rw [if_pos eq]
      exact ⟨fun _ => eq.symm ▸ List.Mem.head xs,fun _ => rfl⟩
    · rw [if_neg eq]
      refine ih.trans ⟨fun h => .tail _ h,?_⟩
      intro h
      cases h with
      | head => exact False.elim (eq rfl)
      | tail _ w => exact w

private theorem leaves (t f : List Nat) :
    Conflict t f [] ∨ (∀ j, j ∈ f → assign t j=false) := by
  induction f with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons n xs ih =>
    cases hn : assign t n with
    | true => exact .inl (.wire ((assigned _ _).mp hn) (.head _))
    | false =>
      rcases ih with k|a
      · cases k with
        | wire g m => exact .inl (.wire g (.tail _ m))
      · exact .inr (push hn a)

def Resolves (s : List Demand) :=
  ∀ t f, Conflict t f s ∨ ∃ v, Matches v t f ∧ Meets v s

private theorem atoms (n : Nat) (tail : Resolves s) :
    Resolves (.on (.atom n)::s) ∧ Resolves (.off (.atom n)::s) := by
  constructor
  · intro t f
    rcases tail (n::t) f with proof | ⟨v,h,hv⟩
    · exact .inl (.on_atom proof)
    · exact .inr ⟨v,⟨fun _ m => h.1 _ (.tail _ m),h.2⟩,h.1 _ (.head _),hv⟩
  · intro t f
    rcases tail t (n::f) with proof | ⟨v,h,hv⟩
    · exact .inl (.off_atom proof)
    · exact .inr ⟨v,⟨h.1,fun _ m => h.2 _ (.tail _ m)⟩,h.2 _ (.head _),hv⟩

private theorem prepend (p : Formula) (s : List Demand) (tail : Resolves s) :
    Resolves (.on p::s) ∧ Resolves (.off p::s) := by
  induction p generalizing s with
  | atom n => exact atoms n tail
  | nand p q ih jh =>
    constructor
    · intro t f
      rcases (ih s tail).2 t f with hp|⟨v,h,hv⟩
      · rcases (jh s tail).2 t f with hq|⟨v,h,hv⟩
        · exact .inl (.on_nand hp hq)
        · refine .inr ⟨v,h,?_,hv.2⟩
          change (!(p.eval v && q.eval v))=true
          rw [hv.1]
          cases p.eval v <;> rfl
      · refine .inr ⟨v,h,?_,hv.2⟩
        change (!(p.eval v && q.eval v))=true
        rw [hv.1]
        rfl
    · intro t f
      rcases (ih (.on q::s) (jh s tail).1).1 t f with k|⟨v,h,hv⟩
      · exact .inl (.off_nand k)
      · refine .inr ⟨v,h,?_,hv.2.2⟩
        change (!(p.eval v && q.eval v))=false
        rw [hv.1,hv.2.1]
        rfl

theorem resolve (s : List Demand) : Resolves s := by
  induction s with
  | nil =>
    intro t f
    rcases leaves t f with k|a
    · exact .inl k
    · exact .inr ⟨assign t,⟨fun _ m => (assigned _ _).mpr m,a⟩,True.intro⟩
  | cons d s ih =>
    cases d with
    | on p => exact (prepend p s ih).1
    | off p => exact (prepend p s ih).2

end Conflict

theorem proof_or_counterexample (p : Formula) :
    Provable p ∨ ∃ v : Nat → Bool, p.eval v=false := by
  rcases Conflict.resolve [.off p] [] [] with k|⟨v,_,hv⟩
  · exact .inl k
  · exact .inr ⟨v,hv.1⟩

theorem proof_iff (p : Formula) : Provable p ↔ ∀ v, p.eval v=true := by
  constructor
  · intro h v
    cases hv : p.eval v with
    | true => rfl
    | false =>
      have empty : Conflict.Matches v [] [] :=
        ⟨(fun _ m => nomatch m),(fun _ m => nomatch m)⟩
      exact False.elim (Conflict.sound h v empty ⟨hv,True.intro⟩)
  · intro h
    rcases proof_or_counterexample p with k|⟨v,hv⟩
    · exact k
    · exact Bool.noConfusion ((h v).symm.trans hv)

#print axioms Conflict
#print axioms Provable
#print axioms Conflict.sound
#print axioms Conflict.assigned
#print axioms Conflict.resolve
#print axioms proof_or_counterexample
#print axioms proof_iff
end Concise.NativeIncidenceDiagram.LocalBook
