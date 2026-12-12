import NativeGateUpdate
import NativeClosureSynthesis

/-! The checked closure is the least fixed point of the simultaneous gate update.
A fixed point can also contain facts supported only by a cycle. -/
set_option genInjectivity false
namespace Concise.NativeGateUpdate
open NativeClosureProof

def bits (xs : List Nat) (i : Nat) : Bool := decide (i ∈ xs)

theorem bits_iff (xs : List Nat) (i : Nat) : bits xs i=true ↔ i ∈ xs := by
  simp [bits]

theorem update_true_iff (T : Table) (xs : List Nat) (b : Nat → Bool) (i : Nat) :
    update T xs b i=true ↔
      i ∈ xs ∨ ∃ r, r ∈ T ∧ r.2=i ∧ ∀ j, j ∈ r.1 → b j=true := by
  simp [update]

theorem update_mono (T : Table) (xs : List Nat) {a b : Nat → Bool}
    (hab : ∀ i, a i=true → b i=true) (i : Nat) :
    update T xs a i=true → update T xs b i=true := by
  rw [update_true_iff,update_true_iff]
  rintro (hi|⟨r,hr,he,h⟩)
  · exact .inl hi
  · exact .inr ⟨r,hr,he,fun j hj => hab j (h j hj)⟩

variable {T : Table} {q : Question} {p : Proof}

theorem below_closed (h : complete T q p=true) (b : Nat → Bool)
    (hb : ∀ j, update T q.1 b j=true → b j=true) (i : Nat) (hi : i ∈ q.2) : b i=true := by
  apply (least h i).mp hi (fun j => b j=true)
  · intro r hr hs
    exact hb r.2 ((update_true_iff _ _ _ _).mpr (.inr ⟨r,hr,rfl,hs⟩))
  · intro j hj
    exact hb j ((update_true_iff _ _ _ _).mpr (.inl hj))

theorem update_least (h : complete T q p=true) :
    update T q.1 (bits q.2)=bits q.2 := by
  have hsub (i : Nat) : update T q.1 (bits q.2) i=true → bits q.2 i=true := by
    rw [update_true_iff,bits_iff]
    rintro (hi|⟨r,hr,rfl,hs⟩)
    · exact (least h i).mpr fun _ _ hx => hx i hi
    · exact fixed h r hr fun j hj => (bits_iff _ _).mp (hs j hj)
  funext i
  exact Bool.eq_iff_iff.mpr ⟨hsub i,fun hi =>
    below_closed h _ (update_mono T q.1 hsub) i ((bits_iff _ _).mp hi)⟩

theorem below (h : complete T q p=true) (b : Nat → Bool)
    (hb : update T q.1 b=b) (i : Nat) (hi : i ∈ q.2) : b i=true :=
  below_closed h b (fun _ hj => by rwa [hb] at hj) i hi

end Concise.NativeGateUpdate
