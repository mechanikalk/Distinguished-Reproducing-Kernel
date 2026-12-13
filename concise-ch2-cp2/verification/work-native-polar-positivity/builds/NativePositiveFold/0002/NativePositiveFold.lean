import NativePositiveReflection
import NativePositiveTable

/-! Add the justification of the previous checker as one new address.
Each extension uses only earlier addresses to validate its new rule.
Projecting the support witnesses back shows no solutions are gained.
The forward direction shows none are lost. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Question Interpretation Holds Valid Models)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure Level where
  count : Nat
  table : Table
  value : Interpretation

def Level.assertion (s : Level) (Q : X → X → Prop) (e f i : X) :=
  Certificate Q e f i s.table s.value

def Level.extend (s : Level) (Q : X → X → Prop) (e f i : X) : Level :=
  ⟨s.count.succ,s.table ++ [(Before s.count,s.count)],
    fun j => if j=s.count then s.assertion Q e f i else s.value j⟩

def levels (Q : X → X → Prop) (e f i : X) : Nat → Level
  | .zero => ⟨20,extended,readings Q e f i⟩
  | .succ n => (levels Q e f i n).extend Q e f i

structure Adequate (Q : X → X → Prop) (e f i : X) (s : Level) : Prop where
  index : Indexed s.table s.count
  bound : ∀ j, s.value j → j<s.count
  full : Three Q e f i ↔ ∀ j, j<s.count → s.value j
  reflect : LocalCheck.Supported s.table s.value → Three Q e f i

variable {s : Level} {j : Nat}

theorem Level.previous (s : Level) (Q : X → X → Prop) (e f i : X) (lt : j<s.count) :
    (s.extend Q e f i).value j ↔ s.value j := by
  change (if j=s.count then s.assertion Q e f i else s.value j) ↔ _
  rw [if_neg (Nat.ne_of_lt lt)]

theorem Level.new_claim (s : Level) (Q : X → X → Prop) (e f i : X) :
    (s.extend Q e f i).value s.count ↔ s.assertion Q e f i := by
  change (if s.count=s.count then s.assertion Q e f i else s.value s.count) ↔ _
  rw [if_pos rfl]

namespace Adequate
variable (g : Adequate Q e f i s)
include g

theorem interpret (h : Three Q e f i) (n : Nat) :
    ReplayRules.Truth (fun j => LocalCheck.present j (Before s.count)) n ↔ s.value n :=
  LocalCheck.present_iff.trans (before_iff.trans ⟨g.full.mp h n,g.bound n⟩)

theorem equation (h : Three Q e f i) : SupportedExactly s.table s.value := by
  intro n
  constructor
  · intro hn
    obtain ⟨r,hr,eq⟩ := g.index.cover n (g.bound n hn)
    exact ⟨r,hr,eq,fun j hj => g.full.mp h j (g.index.inputs r hr j hj)⟩
  · rintro ⟨r,hr,rfl,_⟩
    exact g.full.mp h _ (g.index.bound r hr)

theorem justified (h : Three Q e f i) : s.assertion Q e f i :=
  h.certificate (g.equation h) g.index.proper (g.interpret h)

/-- The added instruction is valid before asking whether the extended
system has a solution. Its admitted premises contain no new address. -/
theorem extension_rule :
    Valid (s.extend Q e f i).value (Before s.count,s.count) := by
  intro old
  apply (s.new_claim Q e f i).mpr
  apply g.justified
  exact g.full.mpr (fun n hn => (s.previous Q e f i hn).mp (old n (before_iff.mpr hn)))

theorem project (t : LocalCheck.Supported (s.extend Q e f i).table (s.extend Q e f i).value) :
    LocalCheck.Supported s.table s.value := by
  intro n hn
  have lt := g.bound n hn
  obtain ⟨a,ha,eq,hp⟩ := t n ((s.previous Q e f i lt).mpr hn)
  rcases split_table ha with member | final
  · exact ⟨a,member,eq,fun j hj =>
      (s.previous Q e f i (g.index.inputs a member j hj)).mp (hp j hj)⟩
  · subst a
    exact False.elim (Nat.ne_of_lt lt eq.symm)

theorem next : Adequate Q e f i (s.extend Q e f i) := by
  refine ⟨g.index.next,?_,⟨?_,?_⟩,fun t => g.reflect (g.project t)⟩
  · intro n hn
    change n<s.count.succ
    change (if n=s.count then s.assertion Q e f i else s.value n) at hn
    split at hn
    · subst n; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (g.bound n hn)
  · intro h n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he|lt
    · subst n; exact (s.new_claim Q e f i).mpr (g.justified h)
    · exact (s.previous Q e f i lt).mpr (g.full.mp h n lt)
  · intro all
    exact g.full.mpr (fun n hn =>
      (s.previous Q e f i hn).mp (all n (Nat.lt_succ_of_lt hn)))

theorem exact_iff : SupportedExactly s.table s.value ↔ Three Q e f i :=
  ⟨fun a => g.reflect (fun n => (a n).mp),g.equation⟩

theorem single_iff : LocalCheck.Single s.table s.value ↔ Three Q e f i :=
  ⟨fun a => g.reflect (LocalCheck.supported_of_single a),
    fun h => (g.equation h).single g.index.proper⟩

theorem new_iff : (s.extend Q e f i).value s.count ↔ Three Q e f i :=
  (s.new_claim Q e f i).trans ⟨fun a => g.reflect (fun n => (a.exactSupport n).mp),g.justified⟩

end Adequate

private theorem initial_bound (n : Nat) (h : readings Q e f i n) : n<20 := by
  unfold readings at h
  split at h
  · exact Nat.lt_trans (by assumption : n<17) (by decide)
  split at h
  · subst n; decide
  split at h
  · subst n; decide
  split at h
  · subst n; decide
  · exact False.elim h

theorem adequate (Q : X → X → Prop) (e f i : X) (n : Nat) :
    Adequate Q e f i (levels Q e f i n) := by
  induction n with
  | zero =>
    change Adequate Q e f i ⟨20,extended,readings Q e f i⟩
    exact ⟨extended_indexed,initial_bound,⟨fun h j => (h.twenty j).mpr,
      fun all => twenty_iff.mp (fun j => ⟨initial_bound j,all j⟩)⟩,
      fun a => single_iff_three.mp ((LocalCheck.single_iff extended_proper).mpr a)⟩
  | succ _ ih => exact ih.next

theorem folded_iff (n : Nat) :
    (levels Q e f i n.succ).value (levels Q e f i n).count ↔ Three Q e f i :=
  (adequate Q e f i n).new_iff

theorem solution_unchanged (n : Nat) :
    let s := levels Q e f i n
    (SupportedExactly s.table s.value ↔ Membership Q e f i) ∧
      (LocalCheck.Single s.table s.value ↔ Membership Q e f i) :=
  let g := adequate Q e f i n
  ⟨g.exact_iff.trans membership_iff.symm,g.single_iff.trans membership_iff.symm⟩

/-- Omit the address certifying the preceding inference rules. The
next checker restores it in one instruction from the older premises. -/
theorem Three.fold_back (h : Three Q e f i) (n : Nat) :
    let s := levels Q e f i n
    let t := levels Q e f i n.succ
    s.assertion Q e f i ∧ t.value s.count ∧ s.count ∉ Before s.count ∧
    Holds t.value (Before s.count) ∧
    ∃ k, LocalCheck.check t.table (Before s.count,[s.count]) [k]=true ∧
      Provable (Formula.consequence t.table (Before s.count,[s.count])) ∧
      Forced Q e f (Formula.consequence t.table (Before s.count,[s.count])) := by
  let s := levels Q e f i n
  let g := adequate Q e f i n
  let r : Rule := (Before s.count,s.count)
  have member : r ∈ (s.extend Q e f i).table := List.mem_append_right _ (.head _)
  obtain ⟨k,hk⟩ := LocalCheck.single member
  exact ⟨g.justified h,g.new_iff.mpr h,g.index.next.proper r member,
    fun j hj => (s.previous Q e f i (before_iff.mp hj)).mpr (g.full.mp h j (before_iff.mp hj)),
    k,hk,(proof_iff_check _ _).mpr ⟨[k],hk⟩,(h.forced_check _ _).mpr ⟨[k],hk⟩⟩

#print axioms Adequate.extension_rule
#print axioms Adequate.project
#print axioms adequate
#print axioms folded_iff
#print axioms solution_unchanged
#print axioms Three.fold_back
end Concise.NativeIncidenceDiagram.LocalBook
