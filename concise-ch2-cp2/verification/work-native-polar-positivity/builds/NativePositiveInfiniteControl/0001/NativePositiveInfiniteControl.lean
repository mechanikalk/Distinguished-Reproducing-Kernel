import NativePositiveInfinite
import NativePositiveControl

/-! Exact support allows any constant proposition. If a proposition
is equivalent to a wire in a supported interpretation, its proof is
equivalent to inhabitation of that interpretation. The separate tests
for deletion concern validity of instructions. A counterassignment to
entailment need not itself satisfy an exact support equation. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Interpretation Holds Models)
open NativeIncidencePlane (Origin)
open ReplayRules (Truth)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {T : Table} {r a : Rule} {V : Interpretation}

theorem constant_equation (P : Prop) : InfiniteEquation (fun _ => P) :=
  infinite_iff.mpr (fun _ => Iff.rfl)

theorem InfiniteEquation.represented (h : InfiniteEquation V) {P : Prop} {n : Nat}
    (eq : V n ↔ P) : (∃ j, V j) ↔ P :=
  ⟨fun hv => eq.mp (infinite_nonempty_iff.mp ⟨h,hv⟩ n),
    fun hp => ⟨n,eq.mpr hp⟩⟩

theorem constant_nonempty (P : Prop) :
    (InfiniteEquation (fun _ => P) ∧ ∃ _ : Nat, P) ↔ P :=
  ⟨fun h => (h.1.represented (n:=16) Iff.rfl).mp h.2,
    fun hp => ⟨constant_equation P,16,hp⟩⟩

theorem equation_does_not_force (n : Nat) : ¬ (∀ V, InfiniteEquation V → V n) :=
  fun g => g _ (constant_equation False)

theorem support_reflection_iff (n : Nat) (P : Prop) :
    (∀ V, InfiniteEquation V → (V n ↔ P) → ∃ j, V j) ↔ P :=
  ⟨fun g => (constant_nonempty P).mp
      ⟨constant_equation P,g _ (constant_equation P) Iff.rfl⟩,
    fun hp _ h eq => (h.represented eq).mpr hp⟩

theorem listed_single_head (hr : Listed r) (ha : Listed a) (eq : a.2=r.2) : a=r := by
  rcases hr with g|⟨n,ge,rfl⟩ <;> rcases ha with k|⟨m,le,rfl⟩
  · exact extended_single_head g k eq
  · have h : m=r.2 := eq
    exact False.elim (Nat.not_lt_of_ge le (h.symm ▸ extended_indexed.bound r g))
  · have h : a.2=n := eq
    exact False.elim (Nat.not_lt_of_ge ge (h ▸ extended_indexed.bound a k))
  · have h : m=n := eq
    exact h ▸ rfl

theorem listed_erasure (hr : Listed r) :
    (∀ a, Listed a → a≠r → Holds (Truth (Missing r.2)) a.1 → Truth (Missing r.2) a.2) ∧
    Holds (Truth (Missing r.2)) r.1 ∧ ¬ Truth (Missing r.2) r.2 :=
  ⟨fun _ ha ne _ => missing_iff.mpr (fun eq => ne (listed_single_head hr ha eq)),
    (missing_model [] (listed_proper hr)).2.1,fun g => missing_iff.mp g rfl⟩

theorem listed_independent (hr : Listed r) (ht : ∀ a, a ∈ T → Listed a ∧ a≠r) :
    ¬ ∃ p, LocalCheck.check T (TestRule r) p=true := by
  rintro ⟨p,hp⟩
  obtain ⟨obey,on,off⟩ := listed_erasure hr
  have model : Models (Truth (Missing r.2)) T :=
    fun a ha => obey a (ht a ha).1 (ht a ha).2
  exact off (ReplayRules.valid hp _ model on r.2 (.head _))

theorem Three.listed_countermodel (h : Three Q e f i)
    (hr : Listed r) (ht : ∀ a, a ∈ T → Listed a ∧ a≠r) :
    ¬ Forced Q e f (Formula.consequence T (TestRule r)) ∧
    ∃ o w, Origin Q o ∧ Pins Q e f w ∧
      (Formula.manual T).Draw Q e f w e ∧
      (Formula.wiresOn r.1).Draw Q e f w e ∧ (Formula.wiresOn [r.2]).Draw Q e f w o :=
  ⟨fun g => listed_independent hr ht ((h.forced_check _ _).mp g),
    (h.countermodel _ _).resolve_left (listed_independent hr ht)⟩

#print axioms constant_equation
#print axioms InfiniteEquation.represented
#print axioms constant_nonempty
#print axioms equation_does_not_force
#print axioms support_reflection_iff
#print axioms listed_single_head
#print axioms listed_erasure
#print axioms listed_independent
#print axioms Three.listed_countermodel
end Concise.NativeIncidenceDiagram.LocalBook
