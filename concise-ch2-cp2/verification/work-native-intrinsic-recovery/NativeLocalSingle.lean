import NativeLocalCheck

/-! A single successful step can add only its head. When that head
was absent initially, the trace identifies a supporting rule even
if the interpretation fails to be closed under other rules. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.LocalCheck
open NativeClosureProof (Table Interpretation Holds)
variable {T : Table} {V : Interpretation}

def Single (T : Table) (V : Interpretation) :=
  ∀ n, V n → ∃ xs k, n ∉ xs ∧ Holds V xs ∧ check T (xs,[n]) [k]=true

def Supported (T : Table) (V : Interpretation) :=
  ∀ n, V n → ∃ r ∈ T, r.2=n ∧ Holds V r.1

theorem supported_of_single (h : Single T V) : Supported T V := by
  intro n hn
  obtain ⟨xs,k,miss,hx,hk⟩ := h n hn
  unfold check at hk
  rw [run] at hk
  cases e : fetch T k with
  | none => rw [e] at hk; exact Bool.noConfusion hk
  | some r =>
    rw [e] at hk
    change (match (if includes xs r.1 then some (r.2 :: xs) else none) with
      | none => false | some ys => includes ys [n])=true at hk
    cases ready : includes xs r.1 with
    | false => rw [ready] at hk; exact Bool.noConfusion hk
    | true =>
      rw [ready] at hk
      change includes (r.2 :: xs) [n]=true at hk
      have hit : n ∈ r.2 :: xs := includes_iff.mp hk n (.head _)
      refine ⟨r,fetch_mem e,?_,fun j hj => hx j (includes_iff.mp ready j hj)⟩
      cases hit with
      | head => rfl
      | tail _ ht => exact False.elim (miss ht)

theorem single_iff (noSelf : ∀ r ∈ T, r.2 ∉ r.1) : Single T V ↔ Supported T V := by
  refine ⟨supported_of_single,?_⟩
  intro h n hn
  obtain ⟨r,hr,rfl,hx⟩ := h n hn
  obtain ⟨k,hk⟩ := single hr
  exact ⟨r.1,k,noSelf r hr,hx,hk⟩

#print axioms Single
#print axioms Supported
#print axioms supported_of_single
#print axioms single_iff
end Concise.NativeIncidenceDiagram.LocalCheck
