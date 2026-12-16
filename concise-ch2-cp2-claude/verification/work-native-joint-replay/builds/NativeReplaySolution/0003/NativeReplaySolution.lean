import NativeReplayBothBooks
import NativeReplayConstructiveGround

/-! For all four sign pairs we construct observations that work for every
choice of register types and contents. At each time the current axis
can perform the code arithmetic used in its own tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeRelationSelection (orthogonal)
open NativeClosureProof (Interpretation)
variable {X I : Type} {Q : X → X → Prop} {u : PointState X (Bank I)}

/-- An accepted interpretation at either orientation is forced at every
address. This quantifies over all nonempty supported valuations. -/
def Reproduces (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  CodeAgreement Q u.e u.f ∧
  ∀ i, PointGround Q u.e u.f i ↔
    Realized Q u i ∧ ∀ V : Interpretation, Equation V → (∃ n, V n) →
      ∀ n, V n ↔ meaning Q u.e u.f i n

theorem Carries.reproduces (h : Carries Q u) : Reproduces Q u := by
  obtain ⟨a,b,_,ha⟩ := h
  have actual := (ha a).mpr (.inl rfl)
  have hg := live_point.mp actual.2.1
  refine ⟨hg.code_arithmetic,fun i => ⟨fun hi => ?_,fun hr => live_point.mp hr.1.2.1⟩⟩
  have live := live_point.mpr hi
  have hu := actual.1.realized .point ((basis_iff .point).mpr live)
  exact ⟨hu,fun V hv hx => Pure.unique_nonempty hv hx live.1 live.2⟩

/-- The existence result has no supplied observation, chart, frame,
proof numbers or realizability hypothesis. The canonical register
extension and the two observations specify the scope of uniqueness. -/
theorem realized_pair (s t : Bool) :
    ∃ (X : Type) (k j : X → X → X), SelfSupporting k j ∧ PointPair k j ∧ FromChords k j ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) ∧
      ∃ l : Relabel (@orthogonal 2) (Incidence k), ∀ (I : Type) (cells : I → X → X),
        ∃ q, Stores k j cells (Incidence k) s t q ∧
          (∀ R a g r, Stores k j cells R a g r → R=Incidence k ∧ a=s ∧ g=t ∧ r=q) ∧
          (∀ n, BothBooks l q n ∧ Reproduces (Incidence k) (q n)) := by
  obtain ⟨X,k,j,h,hs,ht⟩ := point_witness s t
  obtain ⟨l⟩ := (compatible_iff _).mp (compatible_pair ((point_pair_iff k j).mp h))
  refine ⟨X,k,j,(support_iff k j).mpr h,h,h.to_chords,hs,ht,l,fun I cells => ?_⟩
  obtain ⟨a,g,q,hq,hu,ha,hg,_⟩ := (journal_solution k j cells).mp h
  have he : a=s := by
    have hh := ha.symm.trans hs
    cases a <;> cases s <;> simp at hh ⊢
  have hf : g=t := by
    have hh := hg.symm.trans ht
    cases g <;> cases t <;> simp at hh ⊢
  subst a g
  exact ⟨q,hq,hu,fun n => ⟨hq.both l n,(hq.carries n).reproduces⟩⟩

#print axioms Carries.reproduces
#print axioms realized_pair
end Concise.NativeIncidenceDiagram.Journal
