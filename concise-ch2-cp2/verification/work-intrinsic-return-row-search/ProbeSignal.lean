import Init

set_option autoImplicit false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
variable {τ : Nat → Bool}

/-- A hit is a finite witness. A stage admits only test indices through j. -/
def pg_hit (τ : Nat → Bool) := ∃ i, τ i = true

def pg_seen (τ : Nat → Bool) (j : Nat) := ∃ i, i ≤ j ∧ τ i = true

theorem pg_expand {i j : Nat} (ij : i ≤ j) (h : pg_seen τ i) : pg_seen τ j := by
  obtain ⟨k,ki,t⟩ := h
  exact ⟨k,Nat.le_trans ki ij,t⟩

theorem pg_found {i : Nat} (h : pg_seen τ i) : pg_hit τ := by
  obtain ⟨k,_,t⟩ := h
  exact ⟨k,t⟩

theorem pg_finite (P : Nat → Prop) (test : ∀ i, P i ∨ ¬ P i) (j : Nat) :
    (∃ i, i ≤ j ∧ P i) ∨ ¬ (∃ i, i ≤ j ∧ P i) := by
  induction j with
  | zero =>
    rcases test 0 with p|n
    · exact .inl ⟨0,Nat.le_refl _,p⟩
    right
    rintro ⟨i,hi,t⟩
    exact n (Nat.eq_zero_of_le_zero hi ▸ t)
  | succ j ih =>
    rcases ih with ⟨i,ij,t⟩|no
    · exact .inl ⟨i,Nat.le.step ij,t⟩
    rcases test j.succ with yes|neg
    · exact .inl ⟨_,Nat.le_refl _,yes⟩
    right
    rintro ⟨i,hi,t⟩
    rcases Nat.eq_or_lt_of_le hi with e|l
    · exact neg (Eq.mp (congrArg P e) t)
    exact no ⟨i,Nat.le_of_lt_succ l,t⟩

theorem pg_test (τ : Nat → Bool) (j : Nat) : pg_seen τ j ∨ ¬ pg_seen τ j :=
  pg_finite (fun i => τ i = true) (fun _ => Decidable.em _) j

#print axioms pg_hit
#print axioms pg_seen
#print axioms pg_expand
#print axioms pg_found
#print axioms pg_finite
#print axioms pg_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
