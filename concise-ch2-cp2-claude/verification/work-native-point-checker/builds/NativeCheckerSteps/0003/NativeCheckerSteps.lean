import NativeCheckerEncode

/-! Factor the two acceptance predicates into a final test and a single
instruction followed by the rest of the script. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open LocalCheck (check includes fetch run)
variable {U : Program X} {us vs ks : List X} {T : Table} {k : Nat} {xs ys p : List Nat}

theorem final_test : Accept Q e f U us vs [] ↔ Covers Q e f us vs e := by
  constructor
  · rintro ⟨ws,g,c⟩
    change us=ws at g
    exact g.symm ▸ c
  · exact fun c => ⟨us,rfl,c⟩

theorem next_test :
    Accept Q e f U us vs (x::ks) ↔
    ∃ s, Locate Q e f U x s ∧ Covers Q e f us s.1 e ∧ Accept Q e f U (s.2::us) vs ks := by
  constructor
  · rintro ⟨ws,g,c⟩
    rw [Replay] at g
    obtain ⟨s,l,a,b⟩ := g
    exact ⟨s,l,a,ws,b,c⟩
  · rintro ⟨s,l,a,ws,b,c⟩
    exact ⟨ws,⟨s,l,a,b⟩,c⟩

theorem numbered_step :
    check T (xs,ys) (k::p)=true ↔
    ∃ r, fetch T k=some r ∧ includes xs r.1=true ∧ check T (r.2::xs,ys) p=true := by
  constructor
  · intro ok
    unfold check at ok
    rw [run] at ok
    cases tab : fetch T k with
    | none => rw [tab] at ok; exact False.elim (Bool.noConfusion ok)
    | some r =>
      rw [tab] at ok
      change (match (if includes xs r.1 then run T (r.2 :: xs) p else none) with
        | none => false | some zs => includes zs ys)=true at ok
      cases ready : includes xs r.1 with
      | false => rw [ready] at ok; exact False.elim (Bool.noConfusion ok)
      | true => rw [ready] at ok; exact ⟨r,rfl,ready,ok⟩
  · rintro ⟨r,tab,ready,success⟩
    unfold check
    rw [run,tab]
    change (match (if includes xs r.1 then run T (r.2 :: xs) p else none) with
      | none => false | some zs => includes zs ys)=true
    rw [ready]
    exact success

theorem code_line (h : Three Q e f i) (r : Rule) : ∃ s, Line Q e f r s := by
  obtain ⟨s,a⟩ := code h r.1
  obtain ⟨t,b⟩ := number h r.2
  exact ⟨(s,t),a,b⟩

#print axioms final_test
#print axioms next_test
#print axioms numbered_step
#print axioms code_line
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
