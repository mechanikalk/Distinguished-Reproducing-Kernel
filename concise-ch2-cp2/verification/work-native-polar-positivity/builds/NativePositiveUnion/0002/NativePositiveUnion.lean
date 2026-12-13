import NativePositiveFold

/-! Take the union of all finite extensions. Every address already
occurs in a finite table. Its meaning agrees with that of every later
copy, even on arbitrary marked relations. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Interpretation Holds)
variable {X : Type} {Q : X → X → Prop} {e f i : X} {j k n : Nat}

def unionMeaning (Q : X → X → Prop) (e f i : X) : Interpretation :=
  fun j => ∃ n, (levels Q e f i n).value j

theorem count_lower (Q : X → X → Prop) (e f i : X) (n : Nat) :
    20 ≤ (levels Q e f i n).count ∧ n < (levels Q e f i n).count := by
  induction n with
  | zero => exact ⟨Nat.le_refl 20,(by decide : 0 < 20)⟩
  | succ n ih => exact ⟨Nat.le.step ih.1,Nat.succ_lt_succ ih.2⟩

theorem level_monotone (Q : X → X → Prop) (e f i : X) (le : k≤n) :
    (levels Q e f i k).count ≤ (levels Q e f i n).count := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le.step ih

theorem level_agree (le : k≤n) (lt : j<(levels Q e f i k).count) :
    (levels Q e f i n).value j ↔ (levels Q e f i k).value j := by
  induction le with
  | refl => exact Iff.rfl
  | @step m hl ih =>
    have bound := Nat.lt_of_lt_of_le lt (level_monotone Q e f i hl)
    exact ((levels Q e f i m).previous Q e f i bound).trans ih

theorem union_agree (lt : j<(levels Q e f i k).count) :
    unionMeaning Q e f i j ↔ (levels Q e f i k).value j := by
  refine ⟨?_,fun v => ⟨k,v⟩⟩
  rintro ⟨n,v⟩
  rcases Nat.le_total k n with h|h
  · exact (level_agree h lt).mp v
  · exact (level_agree h ((adequate Q e f i n).bound j v)).mpr v

theorem union_initial (lt : j<20) :
    unionMeaning Q e f i j ↔ readings Q e f i j :=
  union_agree (k:=0) lt

theorem union_original (lt : j<17) :
    unionMeaning Q e f i j ↔ meaning Q e f i j :=
  (union_initial (Nat.lt_trans lt (by decide))).trans (old_reading lt)

theorem union_certificate (n : Nat) :
    unionMeaning Q e f i (levels Q e f i n).count ↔ (levels Q e f i n).assertion Q e f i :=
  (union_agree (k:=n.succ) (Nat.lt_succ_self _)).trans ((levels Q e f i n).new_claim Q e f i)

theorem union_complete : (∀ j, unionMeaning Q e f i j) ↔ Three Q e f i := by
  constructor
  · intro all
    exact ((union_certificate 0).mp (all _)).original
  · intro h j
    exact ⟨j,(adequate Q e f i j).full.mp h j (count_lower Q e f i j).2⟩

theorem level_tables (Q : X → X → Prop) (e f i : X) (n : Nat) {r : Rule} :
    r ∈ (levels Q e f i n).table ↔
      r ∈ extended ∨ ∃ j, 20 ≤ j ∧ j < (levels Q e f i n).count ∧ r=(Before j,j) := by
  induction n with
  | zero =>
    constructor
    · exact Or.inl
    · rintro (h|⟨j,g,l,_⟩)
      · exact h
      · exact False.elim (Nat.not_lt_of_ge g l)
  | succ n ih =>
    let s := levels Q e f i n
    change r ∈ s.table ++ [(Before s.count,s.count)] ↔
      r ∈ extended ∨ ∃ j, 20 ≤ j ∧ j < s.count.succ ∧ r=(Before j,j)
    constructor
    · intro h
      rcases split_table h with old|new
      · rcases ih.mp old with h|⟨j,g,l,t⟩
        · exact .inl h
        · exact .inr ⟨j,g,Nat.lt_succ_of_lt l,t⟩
      · exact .inr ⟨s.count,(count_lower Q e f i n).1,Nat.lt_succ_self _,new⟩
    · rintro (h|⟨j,g,l,t⟩)
      · exact List.mem_append_left _ (ih.mpr (.inl h))
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|lt
        · subst j; subst r; exact List.mem_append_right _ (.head _)
        · exact List.mem_append_left _ (ih.mpr (.inr ⟨j,g,lt,t⟩))

#print axioms count_lower
#print axioms union_agree
#print axioms union_original
#print axioms union_certificate
#print axioms union_complete
#print axioms level_tables
end Concise.NativeIncidenceDiagram.LocalBook
