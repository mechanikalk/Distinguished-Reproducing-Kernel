import NativePositivePressure
import NativePositiveInfinite
import NativePositiveUnion

/-! The countable equation is independent of the chosen relation.
Its geometric interpretation constrains the old values and includes
the validity of every earlier finite stage. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Interpretation Holds Valid Models)
variable {X : Type} {Q : X → X → Prop} {e f i : X} {r : Rule}

theorem listed_iff (Q : X → X → Prop) (e f i : X) :
    Listed r ↔ ∃ n, r ∈ (levels Q e f i n).table := by
  constructor
  · rintro (h|⟨j,g,eq⟩)
    · exact ⟨0,h⟩
    · exact ⟨j,(level_tables Q e f i j).mpr (.inr ⟨j,g,(count_lower Q e f i j).2,eq⟩)⟩
  · rintro ⟨n,hr⟩
    rcases (level_tables Q e f i n).mp hr with h|⟨j,g,_,eq⟩
    · exact .inl h
    · exact .inr ⟨j,g,eq⟩

/-- No assumption of a true address. If a fork existed it would force
separation through the equation. That conditional already implies
separation on every relation, so address zero is true. -/
theorem union_inhabited (u : InfiniteEquation (unionMeaning Q e f i)) :
    unionMeaning Q e f i 0 := by
  have all := infinite_iff.mp u
  apply (union_original (by decide : 0<17)).mpr
  apply force_separation
  intro fork
  have t := (union_original (Q:=Q) (e:=e) (f:=f) (i:=i) (by decide : 15<17)).mpr fork
  exact (union_original (Q:=Q) (e:=e) (f:=f) (i:=i) (by decide : 0<17)).mp
    ((all 0).mpr ((all 15).mp t))

theorem geometric_fixed_iff :
    InfiniteEquation (unionMeaning Q e f i) ↔ Pressure Q e f i := by
  refine Iff.trans ?_ pressure_iff.symm
  exact ⟨fun h => union_complete.mp (infinite_nonempty_iff.mp ⟨h,0,union_inhabited h⟩),
    fun h => (infinite_nonempty_iff.mpr (union_complete.mpr h)).1⟩

theorem solution_projects :
    InfiniteEquation (unionMeaning Q e f i) ↔ Membership Q e f i :=
  geometric_fixed_iff.trans (pressure_iff.trans membership_iff.symm)

theorem InfiniteEquation.geometry (u : InfiniteEquation (unionMeaning Q e f i)) :
    Three Q e f i := (geometric_fixed_iff.mp u).three

/-- A true address in the union has a finite justification. The proof
and its checker are members of the next table through its certificate. -/
theorem InfiniteEquation.finite_recovery (u : InfiniteEquation (unionMeaning Q e f i)) (j : Nat) :
    ∃ n xs k, let s := levels Q e f i n
      j<s.count ∧ j ∉ xs ∧ Holds (unionMeaning Q e f i) xs ∧
      LocalCheck.check s.table (xs,[j]) [k]=true ∧
      Provable (Formula.consequence s.table (xs,[j])) ∧
      Forced Q e f (Formula.consequence s.table (xs,[j])) ∧
      unionMeaning Q e f i s.count ∧ s.assertion Q e f i := by
  have h := u.geometry
  have g := adequate Q e f i j
  have cert := g.justified h
  have lt := (count_lower Q e f i j).2
  obtain ⟨xs,k,missing,hx,ok,test,proof⟩ := cert.recover j (g.full.mp h j lt)
  exact ⟨j,xs,k,lt,missing,fun t ht => ⟨j,hx t ht⟩,ok,proof,test,
    (union_certificate _).mpr cert,cert⟩

/-- Every rule, including every added verification rule, occurs in a
finite table with its own check. Both the rule and that table are
represented by point diagrams at the interpretation of the solution. -/
theorem InfiniteEquation.rule_recovery (u : InfiniteEquation (unionMeaning Q e f i))
    (hr : Listed r) :
    r.2 ∉ r.1 ∧ Valid (unionMeaning Q e f i) r ∧
    ∃ n w k, let s := levels Q e f i n
      r ∈ s.table ∧ OnPoints Q e f s.table s.value w ∧
      (Formula.instruction r).Draw Q e f w e ∧
      LocalCheck.check s.table (r.1,[r.2]) [k]=true ∧
      unionMeaning Q e f i s.count ∧ s.assertion Q e f i := by
  obtain ⟨n,hn⟩ := (listed_iff Q e f i).mp hr
  have c := (adequate Q e f i n).justified u.geometry
  obtain ⟨w,hw⟩ := c.represented
  obtain ⟨miss,valid,k,ok⟩ := c.instructions r hn
  exact ⟨miss,fun hp => (u _).mpr ⟨r,hr,rfl,hp⟩,n,w,k,hn,hw,
    (hw.instruction r).mpr valid,ok,(union_certificate n).mpr c,c⟩

theorem InfiniteEquation.unique_values (u : InfiniteEquation (unionMeaning Q e f i))
    {V : Interpretation} (v : InfiniteEquation V) (nonempty : ∃ j, V j) :
    ∀ j, V j ↔ unionMeaning Q e f i j :=
  unique_infinite v nonempty u ⟨0,union_inhabited u⟩

#print axioms listed_iff
#print axioms union_inhabited
#print axioms geometric_fixed_iff
#print axioms solution_projects
#print axioms InfiniteEquation.geometry
#print axioms InfiniteEquation.finite_recovery
#print axioms InfiniteEquation.rule_recovery
#print axioms InfiniteEquation.unique_values
end Concise.NativeIncidenceDiagram.LocalBook
