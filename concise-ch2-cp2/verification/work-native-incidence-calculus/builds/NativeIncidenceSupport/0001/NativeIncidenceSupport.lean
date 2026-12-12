import NativeIncidenceArchive

/-! Distinguish closure under implication from exact support. A supported
valuation gives a producing rule for each true claim, with no seed facts.
The support requirement depends on the chosen presentation of the rules. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof
open NativeSelection (Vec Joint generator overlap balanced)
open NativeRelationSelection (Relation Stable orthogonal)
open NativeIncidenceArchive (Index Supports meaning)
variable {V : Interpretation} {m : Nat}

def Supported (T : Table) (V : Interpretation) : Prop :=
  ∀ i, V i → ∃ r, r ∈ T ∧ r.2=i ∧ Holds V r.1

def Exact (T : Table) (V : Interpretation) : Prop := Models V T ∧ Supported T V

def needs (i j : Nat) : Bool :=
  theory.all (fun r => decide (r.2=i → j ∈ r.1))

def needsEither (i j k : Nat) : Bool :=
  theory.all (fun r => decide (r.2=i → j ∈ r.1 ∨ k ∈ r.1))

theorem backward (hs : Supported theory V) (i j : Nat) (h : needs i j=true)
    (hi : V i) : V j := by
  obtain ⟨r,hr,he,ha⟩ := hs i hi
  exact ha j ((of_decide_eq_true (List.all_eq_true.mp h r hr)) he)

theorem alternative (hs : Supported theory V) (i j k : Nat) (h : needsEither i j k=true)
    (hi : V i) : V j ∨ V k := by
  obtain ⟨r,hr,he,ha⟩ := hs i hi
  exact ((of_decide_eq_true (List.all_eq_true.mp h r hr)) he).imp (ha j) (ha k)

theorem marked_forces (h : Supported theory V) (hm : V marked) :
    Holds V (premises .stable) := by
  have ha := backward h marked matching (by decide) hm
  have hc := backward h matching canonical (by decide) ha
  have hr := backward h canonical repeats (by decide) hc
  intro i hi
  simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> assumption

/-- In a concrete interpretation either m differs from one or m is at
most two. Either fact needs balance. Likewise one of the two exclusions
of dimensions zero and one holds, so a norm test needs a producer. -/
theorem forced_inputs {u v : Vec m} {P : Relation m}
    (h : Supported theory (holds u v P)) : Stable u v P := by
  let V := holds u v P
  have ht : V balancedTrace := by
    by_cases hm : m=1
    · exact backward h bounded balancedTrace (by decide) (show m≤2 by omega)
    · exact backward h notOne balancedTrace (by decide) hm
  have he : V movedUnit ∨ V unit := by
    by_cases hm : m=0
    · exact alternative h notOne movedUnit unit (by decide) (show m≠1 by omega)
    · exact alternative h nonempty movedUnit unit (by decide) hm
  have hw : V movedUnit := by
    rcases he with hw|hu
    · exact hw
    rcases alternative h unit movedUnit joint (by decide) hu with hw|hj
    · exact hw
    have hj' : Joint u v := hj
    have hd := NativeSelection.dimension_of_selected (hj' true)
    subst m
    have hi := NativeSelection.global_isometry
      ((NativeSelection.admits_iff _ _ _).mp (hj' true).2.2).2
    exact (hi u u).trans (hj' true).1
  have hc : overlap (generator u v u) u=0 := by
    rw [NativeReturnObservations.anchor_response,balanced u v ht]
    grind only
  have ho : V incident := by
    change orthogonal (NativeIncidence.line u v 1) u
    change overlap (generator u v u) (generator u v u)=1 at hw
    unfold orthogonal
    rw [NativeIncidence.line_overlap,hw,hc]
    grind only
  exact (stable_iff _ _ _).mp (marked_forces h (backward h incident marked (by decide) ho))

theorem large_false {u v : Vec m} {P : Relation m} {i : Nat} (hi : 30≤i) :
    ¬holds u v P i := by
  obtain ⟨k,rfl⟩ : ∃ k, i=k+30 := ⟨i-30,by omega⟩
  exact fun hf => hf

/-- All declared fact slots have a possible producer using only
declared facts. This is a purely syntactic finite check. -/
theorem producers (i : Nat) (hi : i<30) :
    ∃ r, r ∈ theory ∧ r.2=i ∧ ∀ j, j ∈ r.1 → j<30 := by
  have test : (List.range 30).all (fun a =>
      theory.any (fun r => decide (r.2=a) && r.1.all (fun j => decide (j<30))))=true := by decide
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp test i (List.mem_range.mpr hi))
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp he
  exact ⟨r,hr,of_decide_eq_true h₁,fun j hj => of_decide_eq_true (List.all_eq_true.mp h₂ j hj)⟩

theorem exact_iff (u v : Vec m) (P : Relation m) :
    Exact theory (holds u v P) ↔ Stable u v P := by
  refine ⟨fun h => forced_inputs h.2,fun hs => ⟨valid u v P,?_⟩⟩
  intro i hi
  have hn : i<30 := by
    exact Nat.lt_of_not_ge (fun h => large_false h hi)
  obtain ⟨r,hr,he,hb⟩ := producers i hn
  refine ⟨r,hr,he,fun j hj => ?_⟩
  exact (exact_closure .stable j).mp (List.mem_range.mpr (hb j hj))
    _ (valid u v P) ((stable_iff _ _ _).mpr hs)

theorem decoded_exact {I : Type} {sign : Bool} {a : NativeJointSigned.Input sign (Index I)}
    (ha : Supports a) (u v : Vec m) (P : Relation m) :
    Exact theory (holds u v P) ↔ Joint u v ∧ P=orthogonal := by
  rw [exact_iff]
  constructor
  · intro h
    have hc (i : Nat) (hi : i<30) := (meaning (ha .stable) i).mp (List.mem_range.mpr hi)
      _ (valid u v P) ((stable_iff _ _ _).mpr h)
    exact ⟨hc joint (by decide),hc canonical (by decide)⟩
  · intro h
    have hc (i : Nat) (hi : i<30) := (meaning (ha .reverse) i).mp (List.mem_range.mpr hi)
      _ (valid u v P) ((reverse_iff _ _ _).mpr h)
    exact ⟨⟨hc matching (by decide),hc marked (by decide)⟩,hc repeats (by decide)⟩

end Concise.NativeIncidenceClaims
