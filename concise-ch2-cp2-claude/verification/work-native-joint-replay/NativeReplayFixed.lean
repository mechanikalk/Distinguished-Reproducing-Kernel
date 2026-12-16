import NativeReplayProgram

/-! Exact support is the simultaneous equation saying that an address
is true precisely when some rule for it has all its premises true.
Every production outside the chart address has a premise of lower rank.
This certificate applies to all valuations, including infinite tails. -/
set_option genInjectivity false
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open NativeIncidenceClaims (Exact)
open NativeClaimRecovery (Recoverable)
variable {V : Interpretation}

def Equation (V : Interpretation) :=
  ∀ n, V n ↔ ∃ r ∈ rules, r.2=n ∧ Holds V r.1

theorem equation_exact : Equation V ↔ Exact rules V := by
  constructor
  · intro h
    exact ⟨fun r hr pre => (h _).mpr ⟨r,hr,rfl,pre⟩,fun i => (h i).mp⟩
  · intro h n
    refine ⟨h.2 n,?_⟩
    rintro ⟨r,hr,rfl,hp⟩
    exact h.1 _ hr hp

theorem equation_recovery : Equation V ↔ Recoverable rules V := by
  rw [equation_exact]
  refine ⟨fun h => ⟨h.1,fun i hi => ?_⟩,NativeClaimRecovery.supported⟩
  obtain ⟨r,hr,rfl,pre⟩ := h.2 _ hi
  refine ⟨r.1,(proper _ hr).1,pre,?_⟩
  intro W hw hp j hj
  obtain rfl := List.mem_singleton.mp hj
  exact hw r hr hp

private def rank (n : Nat) : Nat := [2,2,2,3,3,3,4,4,3,3,4,3,4,4,0,1,1,2,3,1,2,2,2,2,2,3,3,3,3,2,2,1,2,3,2][n]?.getD 0

private theorem descends (r : Rule) (hr : r ∈ rules) (hne : r.2≠14) :
    ∃ j ∈ r.1, rank j<rank r.2 := by
  have h : rules.all (fun r => decide (r.2=14) || r.1.any (fun j => decide (rank j<rank r.2)))=true := by
    decide
  have k := List.all_eq_true.mp h r hr
  rw [decide_eq_false hne,Bool.false_or] at k
  obtain ⟨j,hj,hd⟩ := List.any_eq_true.mp k
  exact ⟨j,hj,of_decide_eq_true hd⟩

theorem Equation.chart (h : Equation V) (some : ∃ n, V n) : V 14 := by
  obtain ⟨n,hn⟩ := some
  suffices ∀ m i, rank i<m → V i → V 14 from this _ n (Nat.lt_succ_self _) hn
  intro m
  induction m with
  | zero => exact fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)
  | succ m ih =>
    intro i hi ht
    by_cases he : i=14
    · exact he ▸ ht
    obtain ⟨r,hr,rfl,hp⟩ := (h _).mp ht
    obtain ⟨j,hj,hlt⟩ := descends _ hr he
    exact ih j (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hi)) (hp j hj)

theorem full_equation (hf : ∀ n, V n ↔ n<35) : Equation V := by
  intro n
  constructor
  · intro hn
    obtain ⟨r,hr,he⟩ := has_rule n ((hf _).mp hn)
    exact ⟨r,hr,he,fun j hj => (hf _).mpr ((proper _ hr).2.2.2 _ hj)⟩
  · rintro ⟨r,hr,rfl,_⟩
    exact (hf _).mpr (proper _ hr).2.2.1

theorem empty_equation (hz : ∀ n, ¬ V n) : Equation V := by
  intro n
  refine ⟨fun h => False.elim (hz n h),?_⟩
  rintro ⟨r,hr,_,hp⟩
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (proper _ hr).2.1
  exact False.elim (hz j (hp j hj))

theorem nonempty_iff :
    Equation V ∧ (∃ n, V n) ↔ ∀ n, V n ↔ n<35 := by
  constructor
  · rintro ⟨h,hx⟩ n
    refine ⟨fun hn => ?_,fun hn => (consequence .chart n).mp hn V (equation_exact.mp h).1 ?_⟩
    · obtain ⟨r,hr,rfl,_⟩ := (h n).mp hn
      exact (proper _ hr).2.2.1
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact Equation.chart h hx
  · exact fun hf => ⟨full_equation hf,0,(hf 0).mpr (by decide)⟩

theorem classification :
    Equation V ↔ (∀ n, ¬ V n) ∨ (∀ n, V n ↔ n<35) := by
  constructor
  · intro h
    by_cases hx : ∃ n, V n
    · exact .inr (nonempty_iff.mp ⟨h,hx⟩)
    · exact .inl (fun n hn => hx ⟨n,hn⟩)
  · exact fun h => h.elim empty_equation full_equation

theorem unique_nonempty {W : Interpretation}
    (hv : Equation V) (hx : ∃ n, V n) (hw : Equation W) (hy : ∃ n, W n) :
    ∀ n, V n ↔ W n :=
  fun n => (nonempty_iff.mp ⟨hv,hx⟩ n).trans (nonempty_iff.mp ⟨hw,hy⟩ n).symm

#print axioms Equation
#print axioms equation_exact
#print axioms equation_recovery
#print axioms classification
#print axioms unique_nonempty
end Concise.NativeIncidenceDiagram.Journal
